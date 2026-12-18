/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.Cut

/-!
# Covering one colour by a family of possible step sets

A bit at position d represents the actual directed distance d in the
546-cycle. A core contains the distances of all monochromatic triangles
of one colour. Adding an ordinary distance cannot create a new one.
-/

namespace ClassicalSchur.Row
open ThreeSplit.Cycle

structure Core (c : Colouring) (i : Colour) (F : List Nat) : Prop where
  known : ∀ x ∈ F, pos x ∧ c x = i
  first : ∀ x y, Link c i x y → x ∈ F

variable {c : Colouring} {i : Colour} {F P E : List Nat} {x y z a b m : Nat}

def mask : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| mask xs

def addStep (a x : Nat) := a ||| 2^x ||| 2^(opposite x)

theorem bit_add : (addStep a x).testBit y = true ↔
    a.testBit y = true ∨ x = y ∨ opposite x = y := by
  simp [addStep,Nat.testBit_or,Nat.testBit_two_pow,or_assoc]

theorem bit_mask : (mask F).testBit y = true ↔ y ∈ F := by
  induction F with
  | nil => simp [mask]
  | cons x F ih =>
    rw [mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := x) (b := y)]

def Painted (c : Colouring) (i : Colour) (a : Nat) :=
  ∀ x : Nat, a.testBit x = true → pos x ∧ c x = i

theorem Core.painted (k : Core c i F) : Painted c i (mask F) :=
  fun x e => k.known x (bit_mask.mp e)

theorem Painted.add (p : Painted c i a) (sym : Symmetric c)
    (hx : pos x) (col : c x = i) : Painted c i (addStep a x) := by
  intro y hy
  rcases bit_add.mp hy with h|rfl|rfl
  · exact p _ h
  · exact ⟨hx,col⟩
  · exact ⟨hx.opp,(sym _ hx).trans col⟩

/-- The overlap test checks every pair of previously accepted sites
whose directed difference is x. The other test includes equal summands. -/
def canAdd (a x : Nat) : Bool :=
  !a.testBit (shift x x) && (a &&& ((a >>> x) ||| (a <<< (546-x))) == 0)

private theorem no_sum (k : Core c i F) (hx : pos x) (col : c x = i)
    (outside : x ∉ F) (hy : pos y) (cy : c y = i) (hz : pos z) (cz : c z = i)
    (eq : z = shift x y) : False := by
  have e : gap x z = y := by rw [eq,gap_shift hx.2 hy.2]
  have ne : x ≠ z := by
    intro h
    rw [← h] at e
    unfold gap pos at *
    omega
  exact outside (k.first x z ⟨hx,hz,ne,col,cz,by rwa [e]⟩)

theorem canAdd_of_colour (k : Core c i F) (p : Painted c i a) (hx : pos x)
    (col : c x = i) (outside : x ∉ F) : canAdd a x = true := by
  unfold canAdd
  rw [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
  constructor
  · cases e : a.testBit (shift x x) with
    | false => rfl
    | true => exact False.elim (no_sum k hx col outside hx col (p _ e).1 (p _ e).2 rfl)
  apply Nat.eq_of_testBit_eq
  intro u
  rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  have zero : (0:Nat).testBit u = false := by simp
  rw [zero]
  cases hu : a.testBit u with
  | false => simp
  | true =>
    obtain ⟨pu,cu⟩ := p _ hu
    apply Bool.eq_false_iff.mpr
    intro bad
    simp only [Bool.true_and,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at bad
    rcases bad with high|⟨ge,low⟩
    · obtain ⟨pz,cz⟩ := p _ high
      apply no_sum k hx col outside pu cu pz cz
      exact (Nat.mod_eq_of_lt pz.2).symm
    · obtain ⟨pz,cz⟩ := p _ low
      apply no_sum k hx col outside pu cu pz cz
      unfold shift pos at *
      omega

/-- Search both possibilities at each ordinary label. At a leaf it is
enough to exhibit any member of E containing all the selected steps. -/
def complete (E : List Nat) (a : Nat) : List Nat → Bool
  | [] => E.any fun m => a &&& m == a
  | x::xs => complete E a xs &&
      (!canAdd a x || complete E (addStep a x) xs)

def Supported (c : Colouring) (i : Colour) (a : Nat) (P : List Nat) (m : Nat) :=
  (∀ d : Nat, a.testBit d = true → m.testBit d = true) ∧
  ∀ x ∈ P, c x = i → m.testBit x = true ∧ m.testBit (opposite x) = true

theorem complete_sound (k : Core c i F) (sym : Symmetric c) (p : Painted c i a)
    (good : ∀ x ∈ P, pos x ∧ x ∉ F) (check : complete E a P = true) :
    ∃ m ∈ E, Supported c i a P m := by
  induction P generalizing a with
  | nil =>
    obtain ⟨m,hm,h⟩ := List.any_eq_true.mp check
    refine ⟨m,hm,?_,by simp⟩
    intro d hd
    have e := congrArg (fun z : Nat => z.testBit d) (beq_iff_eq.mp h)
    simpa [Nat.testBit_and,hd] using e
  | cons x xs ih =>
    have g := good x (by simp)
    have short : ∀ y ∈ xs, pos y ∧ y ∉ F :=
      fun _ h => good _ (List.mem_cons_of_mem _ h)
    rw [complete,Bool.and_eq_true,Bool.or_eq_true] at check
    by_cases col : c x = i
    · have active := canAdd_of_colour k p g.1 col g.2
      obtain ⟨m,hm,a1,a2⟩ := ih (p.add sym g.1 col) short
        (check.2.resolve_left (by simp [active]))
      refine ⟨m,hm,fun d h => a1 d (bit_add.mpr (.inl h)),?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact fun _ => ⟨a1 _ (bit_add.mpr (.inr (.inl rfl))),
          a1 _ (bit_add.mpr (.inr (.inr rfl)))⟩
      · exact a2 y h
    obtain ⟨m,hm,a1,a2⟩ := ih p short check.1
    refine ⟨m,hm,a1,?_⟩
    intro y hy cy
    rcases List.mem_cons.mp hy with rfl|h
    · exact False.elim (col cy)
    · exact a2 y h cy

end ClassicalSchur.Row
