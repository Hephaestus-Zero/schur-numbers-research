import ClassicalSchur.LockedEncoding545
import ClassicalSchur.LockedCert545_00
import ClassicalSchur.LockedCert545_01
import ClassicalSchur.LockedCert545_02
import ClassicalSchur.LockedCert545_03
import ClassicalSchur.LockedCert545_04
import ClassicalSchur.LockedCert545_05
import ClassicalSchur.LockedCert545_06
import ClassicalSchur.LockedCert545_07
import ClassicalSchur.LockedCert545_08
import ClassicalSchur.LockedCert545_09
import ClassicalSchur.LockedCert545_10
import ClassicalSchur.LockedCert545_11
import ClassicalSchur.LockedCert545_12
import ClassicalSchur.LockedCert545_13
import ClassicalSchur.LockedCert545_14
import ClassicalSchur.LockedCert545_15
import ClassicalSchur.LockedCert545_16
import ClassicalSchur.LockedCert545_17
import ClassicalSchur.LockedCert545_18
import ClassicalSchur.LockedCert545_19
import ClassicalSchur.LockedCert545_20
import ClassicalSchur.LockedCert545_21
import ClassicalSchur.LockedCert545_22

namespace ClassicalSchur.Locked545

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem verified {K : List ℕ} (hk : K ∈ cores) :
    ∃ g, pass K g = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  have h : i < 23 := hi
  interval_cases i
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
  · exact pass16
  · exact pass17
  · exact pass18
  · exact pass19
  · exact pass20
  · exact pass21
  · exact pass22

/-- The word w may be arbitrary away from the fixed entries. -/
theorem distance_by_colour {K : List ℕ} {w f : ℕ → Fin 6} (hk : K ∈ cores)
    (hw : Completes K w) (hf : SchurColoring 546 f) :
    editBound K (f 546).val ≤ ((Finset.Icc 1 545).filter fun i => w i ≠ f i).card := by
  obtain ⟨g,hg⟩ := verified hk
  unfold pass at hg
  have h := List.all_eq_true.mp hg (f 546).val (List.mem_range.mpr (f 546).isLt)
  have b := check_sound (w := w) (p := pack K)
    (fun _ h₁ h₂ j he => Fin.ext (packed_colour hk hw h₁ h₂ j.isLt he))
    hf (g (f 546).val) 546 0 (editBound K (f 546).val) (by omega) h
  simpa [changes] using b

/-- Even after relabelling, at least fifty-one fixed positions must change. -/
theorem fixed_distance_by_colour {K : List ℕ} {w f : ℕ → Fin 6} (hk : K ∈ cores)
    (hw : Completes K w) (hf : SchurColoring 546 f) (σ : Equiv.Perm (Fin 6)) :
    editBound K (σ (f 546)).val ≤ ((Finset.Icc 1 545).filter fun i =>
      (K[i-1]?).getD 6 < 6 ∧ w i ≠ σ (f i)).card := by
  let v := fun i => σ (f i)
  have hv : SchurColoring 546 v :=
    fun x y hx hy hxy he h => hf x y hx hy hxy (σ.injective he) (σ.injective h)
  let u := fun i => if (K[i-1]?).getD 6 < 6 then w i else v i
  have hu : Completes K u := by
    intro i c hi hi' he hc
    simpa [u, he, hc] using hw i c hi hi' he hc
  refine le_trans (distance_by_colour hk hu hv) (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨h, ne⟩ := Finset.mem_filter.mp hi
  by_cases hc : (K[i-1]?).getD 6 < 6
  · exact Finset.mem_filter.mpr ⟨h, hc, by simpa [u, hc, v] using ne⟩
  · simp [u, hc] at ne

private theorem minimum_editBound (K : List ℕ) (c : ℕ) : 51 ≤ editBound K c := by
  unfold editBound
  split <;> decide

theorem distance {K : List ℕ} {w f : ℕ → Fin 6} (hk : K ∈ cores)
    (hw : Completes K w) (hf : SchurColoring 546 f) :
    51 ≤ ((Finset.Icc 1 545).filter fun i => w i ≠ f i).card :=
  le_trans (minimum_editBound _ _) (distance_by_colour hk hw hf)

theorem fixed_distance {K : List ℕ} {w f : ℕ → Fin 6} (hk : K ∈ cores)
    (hw : Completes K w) (hf : SchurColoring 546 f) (σ : Equiv.Perm (Fin 6)) :
    51 ≤ ((Finset.Icc 1 545).filter fun i =>
      (K[i-1]?).getD 6 < 6 ∧ w i ≠ σ (f i)).card :=
  le_trans (minimum_editBound _ _) (fixed_distance_by_colour hk hw hf σ)

end ClassicalSchur.Locked545
