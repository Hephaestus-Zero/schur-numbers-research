/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Lifts
import Residues.Intersections

/-! From words to three sets and a count with 91 omitted. -/
namespace ClassicalSchur.Residues

open scoped Classical
noncomputable section

def holes (w : Word) : Family := fun x => ¬∃ c, good w c x

/-- The first ninety labels, excluding the self-opposite residue 91. -/
def noncentral (w : Word) : List Nat :=
  (List.range' 1 90).filter (fun n => decide (deficient w n))

theorem remaining {w : Word} (pr : Proper 546 w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    ∃ a b c : Colour, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ x, holes w x ∨ good w a x ∨ good w b x ∨ good w c x := by
  have h : w 182 ≠ w 364 := pr 182 182 (by decide) (by decide) (by decide) rfl
  let K := (((List.finRange 6).erase (w 182)).erase (w 364)).erase (w 546)
  have bm := (List.mem_erase_of_ne h.symm).mpr (List.mem_finRange (w 364))
  have cm := (List.mem_erase_of_ne hb.symm).mpr
    ((List.mem_erase_of_ne ha.symm).mpr (List.mem_finRange (w 546)))
  have len : K.length = 3 := by
    unfold K
    rw [List.length_erase_of_mem cm, List.length_erase_of_mem bm,
      List.length_erase_of_mem (List.mem_finRange (w 182))]
    rfl
  have nd : K.Nodup := (((List.nodup_finRange _).erase _).erase _).erase _
  have decomp (s : List Colour) (n : s.length = 3) : ∃ a b c, s = [a,b,c] := by
    rcases s with _ | ⟨a,s⟩
    · simp at n
    rcases s with _ | ⟨b,s⟩
    · simp at n
    obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp (show s.length = 1 by
      simp only [List.length_cons] at n; omega)
    exact ⟨a,b,c,by rw [hc]⟩
  obtain ⟨a,b,c,e⟩ := decomp K len
  rw [e] at nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  refine ⟨a,b,c,nd.1.1,nd.1.2,nd.2.1,?_⟩
  intro x
  by_cases bad : ∃ i, good w i x
  · obtain ⟨i,g⟩ := bad
    obtain ⟨p,q,r⟩ := good_outer pr g
    have m : i ∈ K := (List.mem_erase_of_ne r.symm).mpr
      ((List.mem_erase_of_ne q.symm).mpr
      ((List.mem_erase_of_ne p.symm).mpr (List.mem_finRange i)))
    rw [e] at m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl|rfl|rfl
    · exact .inr (.inl g)
    · exact .inr (.inr (.inl g))
    · exact .inr (.inr (.inr g))
  · exact .inl bad

end
end ClassicalSchur.Residues
