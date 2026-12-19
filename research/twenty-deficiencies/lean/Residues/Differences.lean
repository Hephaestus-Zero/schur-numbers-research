/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Deficiency

/-! # Difference sets independent of the choice of lifts -/

namespace ClassicalSchur.Residues

open scoped Classical
noncomputable section

def diff (S : Family) : Family := fun d => ∃ x, S x ∧ S (x+d)
def inside (X A : Family) := ∀ d, diff X d → diff A d
def symm (A : Family) := ∀ x, A x → A (-x)
def evenSite (S : Family) := ∃ x, S x ∧ x.val % 2 = 0
def classSet (A : Family) := symm A ∧ sparse A ∧ ¬A 0 ∧ ¬A 91

variable {w : Word} {a b c : Colour} {A B C H X Y : Family}

theorem inside.self (A : Family) : inside A A := fun _ h => h

theorem inside.sub (h : ∀ x, X x → A x) : inside X A := by
  rintro d ⟨x,hx,hy⟩
  exact ⟨x,h _ hx,h _ hy⟩

theorem inside.trans (h : inside X A) (k : inside A B) : inside X B :=
  fun d e => k d (h d e)

theorem inside.shifted (h : inside X A) (s : R) : inside (shift X s) A := by
  rintro d ⟨x,hx,hy⟩
  apply h
  refine ⟨x+s,hx,?_⟩
  rw [plus_assoc, plus_comm s, ← plus_assoc]
  exact hy

theorem avoids.of_inside (h : avoids w a A) (e : inside X A) : avoids w a X := by
  intro x y hx hy t ht kt eq
  obtain ⟨z,hz,hs⟩ := e (res t) ⟨x,hx,by rw [plus_comm,eq]; exact hy⟩
  exact h _ _ hz hs t ht kt (plus_comm _ _)

/-- The hypothesis checked by the pair tests. The factor size C counts
full residues. Thus the upper bound in sign units is 364 divided by c. -/
def pairCap (A B C : Family) : Prop :=
  ∀ X, inside X A → inside X B → size X ≤ 21 ∧ size X * size C ≤ 728

def tripleCap (A B C : Family) : Prop :=
  ∀ X, inside X A → inside X B → inside X C → size X ≤ 4

theorem pair_capacity (pr : Proper 546 w) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : avoids w a A) (v : avoids w b B) (z : avoids w c C) : pairCap A B C := by
  intro X ha hb
  have x := u.of_inside ha
  have y := v.of_inside hb
  refine ⟨four_left pr ab x y,?_⟩
  have step (t : R) : size (both X (shift C t)) ≤ 4 :=
    three_left pr ab ac bc (x.sub (fun _ h => h.1)) (y.sub (fun _ h => h.1))
      ((z.shifted t).sub fun _ h => h.2)
  have h := total_mono (g:=fun _ => 4) step
  rw [incidences,total_const] at h
  exact h

/-- All properties used by the finite calculation, independent of w. -/
structure Geometry (A B C : Family) (mass : Nat := 142) : Prop where
  aa : classSet A
  bb : classSet B
  cc : classSet C
  ab : separate A B
  bc : separate B C
  ca : separate C A
  first : pairCap B C A
  second : pairCap C A B
  third : pairCap A B C
  four : tripleCap A B C
  covered : size A + size B + size C = mass

theorem Geometry.turn {n : Nat} (g : Geometry A B C n) : Geometry B C A n where
  aa := g.bb
  bb := g.cc
  cc := g.aa
  ab := g.bc
  bc := g.ca
  ca := g.ab
  first := g.second
  second := g.third
  third := g.first
  four X v z u := g.four X u v z
  covered := by have := g.covered; omega

theorem Geometry.holes {n : Nat} (g : Geometry A B C n) :
    ∃ H, System A B C H ∧ size H + n = 182 := by
  let D : Family := fun x => ¬(A x ∨ B x ∨ C x)
  have model : System A B C D := {
    cover := fun x => (Classical.em _).symm
    ab := g.ab, bc := g.bc, ca := g.ca
    ha := fun _ h m => h (.inl m)
    hb := fun _ h m => h (.inr (.inl m))
    hc := fun _ h m => h (.inr (.inr m))
    fa := g.aa.2.1, fb := g.bb.2.1, fc := g.cc.2.1
    four := fun u v t => g.four _
      ((inside.sub (fun _ h => h.1)).trans ((inside.self A).shifted t))
      ((inside.sub (fun _ h => h.2.1)).trans ((inside.self B).shifted u))
      ((inside.sub (fun _ h => h.2.2)).trans ((inside.self C).shifted v))
  }
  have := model.partition
  have := g.covered
  exact ⟨D,model,by omega⟩

end
end ClassicalSchur.Residues
