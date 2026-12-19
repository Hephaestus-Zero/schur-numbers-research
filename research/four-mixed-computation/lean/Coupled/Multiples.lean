/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.NoSeven

/-! # The order-seven exclusion in the original word -/

namespace ClassicalSchur.Coupled.Endpoints
open ThreeSplit GreedyEndpoint ObstructionClosure546

variable {w : Nat → Fin 6} {r : Fin 6}

private theorem size (hc : Proper w) (len : (mixedLabels w).length ≤ 4)
    (a : w 78 = r) (b : w 156 ≠ r) (d : w 234 = r) (e : w 312 ≠ r)
    (h : w 390 = r) (g : w 468 ≠ r) : mixedLabels w ⊆ support := by
  have p : 78 ∈ mixedLabels w := mem_mixedLabels.mpr ⟨by decide,by decide,
    fun eq => g (eq.symm.trans a)⟩
  have m : 156 ∈ mixedLabels w := mem_mixedLabels.mpr ⟨by decide,by decide,
    fun eq => b (eq.trans h)⟩
  have q : 182 ∈ mixedLabels w := mem_mixedLabels.mpr ⟨by decide,by decide,
    fun eq => hc 182 182 (by decide) (by decide) (by decide) ⟨rfl,eq⟩⟩
  have z : 234 ∈ mixedLabels w := mem_mixedLabels.mpr ⟨by decide,by decide,
    fun eq => e (eq.symm.trans d)⟩
  exact ThreeSplit.Cycle.saturated (L := support) (M := mixedLabels w) (by decide +kernel)
    (by intro x hx; simp only [support,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl <;> assumption) len

private theorem exclude (hc : Proper w) (sub : mixedLabels w ⊆ support)
    (one : w 78 = r) (five : w 390 = r) {g : Nat → Fin 6}
    (choice : ∀ u, Label u → MixedPairCore.Available 546 w u (g u))
    (first : g 78 = r) (second : g 156 = r) (third : g 234 ≠ r) : False := by
  let encode := ColourPresence.encode (w 546)
  let f := fun x => encode (g x)
  have eq (u : Nat) (hu : Label u) (v : Nat) (hv : Label v) (e : f u = f v) : g u = g v :=
    ColourPresence.encode_injective (choice _ hu).1 (choice _ hv).1 e
  have co : Covers f support := by
    intro u v s a b d e h tr
    exact covers_of_available hc choice sub _ _ _ a b d (eq _ a _ b e) (eq _ b _ d h) tr
  have pair : f 78 = f 156 := congrArg encode (first.trans second.symm)
  have diff : f 78 ≠ f 234 := fun h => third ((eq 78 (by unfold Label; decide) 234
    (by unfold Label; decide) h).symm.trans first)
  by_cases centre : f 78 = f 182
  · have red (u : Nat) (hu : Label u) (h : f 78 = f u) : g u = r :=
      (eq 78 (by unfold Label; decide) u hu h).symm.trans first
    have both (u : Nat) (lo : 1 ≤ u) (hi : u ≤ 272) (absent : u ∉ support)
        (h : f 78 = f u) : w u = r ∧ w (546-u) = r := by
      have same : w u = w (546-u) := Classical.byContradiction
        (fun e => absent (sub (mem_mixedLabels.mpr ⟨lo,hi,e⟩)))
      have lab : Label u := ⟨lo,by omega⟩
      have g := (choice u lab).2
      rw [red u lab h,same] at g
      exact ⟨same.trans (g.elim id id),g.elim id id⟩
    have no {x y z : Nat} (hx : w x = r) (hy : w y = r) (hz : w z = r)
        (p : 0 < x) (q : 0 < y) (l : z ≤ 546) (sum : x+y = z) : False := by
      subst z
      exact hc x y p q l ⟨hx.trans hy.symm,hy.trans hz.symm⟩
    have c := (choice 182 (by unfold Label; decide)).2
    rw [red _ (by unfold Label; decide) centre] at c
    have a := both 104 (by decide) (by decide) (by decide)
    have b := both 260 (by decide) (by decide) (by decide)
    have x := both 208 (by decide) (by decide) (by decide)
    have y := both 26 (by decide) (by decide) (by decide)
    rcases c with cr|cr
    · exact central co pair centre diff
        (fun h => no one (a h).1 cr (by decide) (by decide) (by decide) rfl)
        (fun h => no one cr (b h).1 (by decide) (by decide) (by decide) rfl)
        (.inl (fun h => no cr (x h).1 five (by decide) (by decide) (by decide) rfl))
    · exact central co pair centre diff
        (fun h => no one cr (a h).2 (by decide) (by decide) (by decide) rfl)
        (fun h => no one (b h).2 cr (by decide) (by decide) (by decide) rfl)
        (.inr (fun h => no cr (y h).1 five (by decide) (by decide) (by decide) rfl))
  exact apart co pair centre diff

theorem no_seven (hc : Proper w) (len : (mixedLabels w).length ≤ 4) :
    ¬ (greedy 546 w 78 = greedy 546 w 156 ∧ greedy 546 w 78 = greedy 546 w 234) := by
  rintro ⟨ab,ad⟩
  let r := greedy 546 w 78
  obtain ⟨(a : w 78 = r),(b : w 156 = w 546),(d : w 234 = r),(e : w 312 ≠ r),
    (off : w 312 ≠ w 546),(h : w 390 = r),(g : w 468 ≠ r),(u : w 156 ≠ r)⟩ :=
    order_seven (d := 78) (c := w) (r := r) hc (by decide) rfl ab.symm ad.symm
  have change : unused w 234 = 312 := by
    have ne : w 234 ≠ w 546 := fun eq => u (b.trans (eq.symm.trans d))
    rw [unused,ite_eq_right ne]
  have allowed : w (unused w 234) ≠ w 546 := by rwa [change]
  exact exclude hc (size hc len a u d e h g) a h (changed hc allowed)
    (by simp [changeAt,r]) (by simpa [changeAt] using ab.symm)
    (by rw [changeAt,ite_eq_left rfl,change]; exact e)

end ClassicalSchur.Coupled.Endpoints
