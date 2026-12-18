import ClassicalSchur.MarkAveraging42
import ClassicalSchur.TranslationCharge42

/-! Masks from `docs/audits/s6-early-witness-2026-12-17/after42.out` and the
large-row enumeration reduction in `overlap42.md`, both in the main repository. -/

namespace ClassicalSchur.LargeRowMarks42

open ClassicalSchur.CleanRowBounds ClassicalSchur.TranslationCharge42
open Finset

/-- Decode a mask with bit zero marking site zero. -/
def mask (bits : ℕ) : Finset (ZMod 42) :=
  univ.filter fun x => Nat.testBit bits x.val

/-- The four support signatures of the recorded mark checks. -/
inductive Signature where
  | sig905 | sig2149 | sig3109 | sig3237

/-- The column-free 18-mark masks for the search seeds. -/
def mark18 : Signature → Finset (ZMod 42)
  | .sig905 => mask 8060929023
  | .sig2149 => mask 219096871311
  | .sig3109 => mask 63910863
  | .sig3237 => mask 906340348623

theorem mark18_card (s : Signature) : (mark18 s).card = 18 := by
  cases s <;> decide +kernel

theorem mark18_full (s : Signature) : (full (mark18 s)).card = 0 := by
  cases s <;> decide +kernel

theorem mark18_coverage (s : Signature) (x : ZMod 42) :
    (univ.filter fun t => x ∈ translate (mark18 s) t).card = 18 := by
  rw [coverage, mark18_card]

def charge2149 : Finset (ZMod 42) := mask 471132980955
def charge3109 : Finset (ZMod 42) := mask 864147360987
def charge3237 : Finset (ZMod 42) := mask 877837634763

theorem charge2149_sizes : charge2149.card = 24 ∧ (full charge2149).card = 8 := by
  decide +kernel

theorem charge3109_sizes : charge3109.card = 20 ∧ (full charge3109).card = 4 := by
  decide +kernel

theorem charge3237_sizes : charge3237.card = 20 ∧ (full charge3237).card = 4 := by
  decide +kernel

/-- For any 18-mark clean set, a maximizing shift gives the required seed size. -/
theorem maximum_overlap {forbidden : Finset (Finset (ZMod 42))}
    {P A : Finset (ZMod 42)} {j : ℕ} (hsize : P.card = 18)
    (hrotate : ∀ t : ZMod 42, ∀ T, T ∈ forbidden ↔ translate T t ∈ forbidden)
    (hP : Clean forbidden P) (hA : CleanBound forbidden A j) (hlarge : 2 * j < A.card) :
    ∃ t : ZMod 42, (∀ u, (A ∩ translate P u).card ≤ (A ∩ translate P t).card) ∧
      3 * (2 * j + 1) ≤ 7 * (A ∩ translate P t).card ∧ (A ∩ translate P t).card ≤ j := by
  obtain ⟨t, _, hmax, hlo, hhi⟩ := MarkAveraging42.eighteen_marks_maximum univ A
    (translate P) j (by simp) (fun x _ => (coverage P x).trans hsize) hlarge
    (fun t _ => hA _ inter_subset_left ((hP.map (Equiv.addRight t) (hrotate t)).mono
      inter_subset_right))
  exact ⟨t, fun u => hmax u (mem_univ _), hlo, hhi⟩

private theorem overlap_rotate (P A : Finset (ZMod 42)) (u t : ZMod 42) :
    (translate A (-t) ∩ translate P u).card = (A ∩ translate P (u + t)).card := by
  have h := card_map (f := (Equiv.addRight (-t)).toEmbedding)
    (s := A ∩ translate P (u + t))
  rw [map_inter] at h
  change (translate A (-t) ∩ translate (translate P (u + t)) (-t)).card = _ at h
  simpa only [translate_translate, add_assoc, add_neg_cancel, add_zero] using h

/-- Rotate a maximizing overlap to shift zero. The exact seed is `B ∩ P`.
Any intermediate set containing the seed and contained in `B` passes both
the maximum-overlap and task-9 blocking tests along a path to `B`. -/
theorem normalized_completion {forbidden : Finset (Finset (ZMod 42))}
    {P A : Finset (ZMod 42)} {j : ℕ} (hsize : P.card = 18)
    (hrotate : ∀ t : ZMod 42, ∀ T, T ∈ forbidden ↔ translate T t ∈ forbidden)
    (hP : Clean forbidden P) (hA : CleanBound forbidden A j) (hlarge : 2 * j < A.card) :
    ∃ t : ZMod 42, let B := translate A t
      let S := B ∩ P
      3 * (2 * j + 1) ≤ 7 * S.card ∧ S.card ≤ j ∧
      CleanBound forbidden B j ∧
      ∀ C, S ⊆ C → C ⊆ B → ∀ x ∈ B, x ∉ C →
        x ∉ P ∧ x ∈ Allowed forbidden C j ∧
        ∀ u, (insert x C ∩ translate P u).card ≤ S.card := by
  obtain ⟨t, hmax, hlo, hhi⟩ := maximum_overlap hsize hrotate hP hA hlarge
  let B := translate A (-t)
  have hs : (B ∩ P).card = (A ∩ translate P t).card := by
    simpa [B] using overlap_rotate P A 0 t
  have hB := cleanBound_map (Equiv.addRight (-t)) (hrotate (-t)) hA
  refine ⟨-t, ?_⟩
  dsimp only
  refine ⟨by rwa [hs], by rwa [hs], hB, ?_⟩
  intro C hSC hCB x hxB hxC
  refine ⟨fun hxP => hxC (hSC (mem_inter.mpr ⟨hxB, hxP⟩)),
    mem_allowed_of_cleanBound_completion hCB hB hxC hxB, ?_⟩
  intro u
  exact (card_le_card (inter_subset_inter (insert_subset hxB hCB) Subset.rfl)).trans
    (by rw [overlap_rotate, hs]; exact hmax _)

end ClassicalSchur.LargeRowMarks42
