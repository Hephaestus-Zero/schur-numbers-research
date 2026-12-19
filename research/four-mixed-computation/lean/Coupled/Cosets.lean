/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Locality

/-! # The row rule for every subgroup of the cycle of length 546 -/

namespace ClassicalSchur.Coupled.Locality
open ThreeSplit.Cycle

variable {c : Colouring} {i j k : Colour} {x y g a b n m : Nat}

def subgroup (g : Nat) := List.range' 0 (546 / g) g

private theorem pos_of_dvd (hg : g ∣ 546) : 0 < g := by
  by_cases h : g = 0
  · subst g; simp at hg
  omega

theorem point (hg : g ∣ 546) : x ∈ subgroup g ↔ x < 546 ∧ x % g = 0 := by
  have eq := Nat.mul_div_cancel' hg
  rw [subgroup,List.mem_range']
  constructor
  · rintro ⟨z,hz,rfl⟩
    have lt := Nat.mul_lt_mul_of_pos_left hz (pos_of_dvd hg)
    rw [eq] at lt
    simp [lt]
  · rintro ⟨hx,h⟩
    have e : g * (x/g) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
    exact ⟨x/g,Nat.lt_of_mul_lt_mul_left (a := g) (by rw [e,eq]; exact hx),by simp [e]⟩

theorem row_gap (hg : g ∣ 546) (hx : x < 546) (hy : y < 546) :
    gap x y % g = 0 ↔ x % g = y % g := by
  constructor
  · intro h
    have good := congrArg (fun a => a % g) (shift_gap hx hy)
    change shift x (gap x y) % g = y % g at good
    rw [shift,Nat.mod_mod_of_dvd _ hg,Nat.add_mod,h,Nat.add_zero,Nat.mod_mod] at good
    exact good
  intro same
  have e : (x + (y + 546 - x)) % g = x % g := by
    rw [Nat.add_sub_of_le (by omega),Nat.add_mod,Nat.mod_eq_zero_of_dvd hg,Nat.add_zero,
      Nat.mod_mod,same]
  obtain ⟨u,v,h⟩ := Nat.mod_eq_mod_iff.mp e
  rw [gap,Nat.mod_mod_of_dvd _ hg]
  exact (Nat.mod_eq_mod_iff.mpr (show ∃ a b, y+546-x+a*g = 0+b*g from
    ⟨u,v,by omega⟩)).trans (Nat.zero_mod _)

theorem grouped (hg : g ∣ 546) : Rows (fun x => x % g) (subgroup g) := by
  refine ⟨List.nodup_range' _ (pos_of_dvd hg),fun _ h => ((point hg).mp h).1,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨u,p⟩ := (point hg).mp hx
    obtain ⟨v,q⟩ := (point hg).mp hy
    exact (point hg).mpr ⟨Nat.mod_lt _ (by decide),(row_gap hg u v).mpr (p.trans q.symm)⟩
  · intro x hx y hy
    apply (point hg).mpr
    refine ⟨Nat.mod_lt _ (by decide),?_⟩
    rw [shift,Nat.mod_mod_of_dvd _ hg,Nat.add_mod,((point hg).mp hx).2,((point hg).mp hy).2]
    simp
  · intro x y hx hy e
    exact (point hg).mpr ⟨Nat.mod_lt _ (by decide),(row_gap hg hx hy).mpr e⟩

def Supported (c : Colouring) (i j : Colour) (g : Nat) :=
  ∀ t ∈ [i,j], ∀ x y, Link c t x y → x % g = 0 ∧ y % g = 0

theorem internal (hg : g ∣ 546) (p : Supported c i j g) :
    Internal c i j (fun x => x % g) := by
  intro x y z hx hy hz xy xz yz mem u v
  have ne : gap x y ≠ gap x z := fun e =>
    yz (by rw [← shift_gap hx hy,e,shift_gap hx hz])
  obtain ⟨a,b⟩ := p _ mem _ _ ⟨gap_pos hx hy xy,gap_pos hx hz xz,ne,rfl,u.symm,
    (congrArg c (gap_gap hx hy hz)).trans v.symm⟩
  exact ⟨(row_gap hg hx hy).mp a,(row_gap hg hx hz).mp b⟩

theorem coset_limit {di dj : Nat} (hg : g ∣ 546) (support : Supported c i j g)
    (s : Symmetric c) (clean : Clean c k) (mi : Bound c [i] a) (mj : Bound c [j] b)
    (ai : 2 ≤ a) (bj : 2 ≤ b) (pair : Bound c [i,j] m)
    (degree : ∀ X, Clique c [k,i,j] X → ∀ h ∈ X,
      (nbr c X h i).length ≤ di ∧ (nbr c X h j).length ≤ dj)
    (upper : Bound c [k,i,j] n) :
    Bound c [k,i,j] (limit n m a b (1+di+dj) (546/g)) := by
  have h := localize (grouped hg) (internal hg support) s clean mi mj ai bj pair degree upper
  rwa [subgroup,List.length_range'] at h

end ClassicalSchur.Coupled.Locality
