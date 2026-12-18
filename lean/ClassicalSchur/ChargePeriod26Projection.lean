import ClassicalSchur.ChargePeriod26Tight

/-! Project period-26 sets and forbidden shifts to the 26-cycle. -/
namespace ClassicalSchur.ChargePeriod26Projection

open ClassicalSchur.TranslationChargeMasks

def support (A : Finset ℕ) : Finset (Fin 26) :=
  Finset.univ.filter fun i => i.val ∈ A

theorem shift26_mem (A : Finset ℕ)
    (hper : ∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A)
    (i : Fin 26) : i.val + 26 ∈ A ↔ i.val ∈ A := by
  have h := hper i.val
  simpa [Nat.mod_eq_of_lt (show i.val < 78 by omega),
    Nat.mod_eq_of_lt (show i.val + 26 < 78 by omega)] using h

theorem shift52_mem (A : Finset ℕ)
    (hper : ∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A)
    (i : Fin 26) : i.val + 52 ∈ A ↔ i.val ∈ A := by
  have h := hper (i.val + 26)
  simp only [Nat.mod_eq_of_lt (show i.val+26+26 < 78 by omega),
    Nat.mod_eq_of_lt (show i.val+26 < 78 by omega)] at h
  convert h.trans (shift26_mem A hper i) using 1

/-- The projected support and the full-column set have equal cardinality. -/
theorem support_card_eq_columns (A : Finset ℕ)
    (hper : ∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A) :
    (support A).card = (fullColumns A).card := by
  classical
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    have hm : i.val ∈ A := (Finset.mem_filter.mp hi).2
    simp only [fullColumns, Finset.mem_filter, Finset.mem_range]
    exact ⟨i.isLt, hm, (shift26_mem A hper i).mpr hm, (shift52_mem A hper i).mpr hm⟩
  · intro i hi j hj hij
    exact Fin.ext hij
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hlt := Finset.mem_range.mp hn'.1
    refine ⟨⟨n, hlt⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'.2.1⟩

theorem support_card_of_period26 (A : Finset ℕ)
    (hA : A ⊆ Finset.range 78)
    (hper : ∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A)
    (hcard : A.card = 39) : (support A).card = 13 := by
  have h1 := ClassicalSchur.ChargePeriod26Tight.period26_card A hA hper
  have h2 := support_card_eq_columns A hper
  omega

/-- Membership below 78 is determined by the projected residue. -/
theorem mem_iff_support (A : Finset ℕ)
    (hper : ∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A)
    {n : ℕ} (hn : n < 78) :
    n ∈ A ↔ (⟨n % 26, Nat.mod_lt _ (by decide)⟩ : Fin 26) ∈ support A := by
  classical
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  let i : Fin 26 := ⟨n % 26, Nat.mod_lt _ (by decide)⟩
  change n ∈ A ↔ i.val ∈ A
  by_cases h0 : n < 26
  · have : i.val = n := Nat.mod_eq_of_lt h0
    rw [this]
  · by_cases h1 : n < 52
    · have he : n = i.val + 26 := by dsimp [i]; omega
      rw [he]
      exact shift26_mem A hper i
    · have he : n = i.val + 52 := by dsimp [i]; omega
      rw [he]
      exact shift52_mem A hper i

/-- A forbidden shift in the 78-cycle remains forbidden after projection. -/
theorem avoidance_projects (A : Finset ℕ)
    (hper : ∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A)
    (d : Fin 26)
    (havoid : ∀ n ∈ A, (n + d.val) % 78 ∉ A) :
    ∀ i ∈ support A, i + d ∉ support A := by
  intro i hi hnext
  have hiA : i.val ∈ A := (Finset.mem_filter.mp hi).2
  have hnextA : i.val+d.val ∈ A := by
    apply (mem_iff_support A hper (by omega : i.val+d.val < 78)).mpr
    have he : (⟨(i.val+d.val)%26, Nat.mod_lt _ (by decide)⟩ : Fin 26) = i+d := by
      apply Fin.ext
      simp [Fin.val_add]
    rw [he]
    exact hnext
  have := havoid i.val hiA
  rw [Nat.mod_eq_of_lt (show i.val+d.val < 78 by omega)] at this
  exact this hnextA

/-- Projection also handles any natural representative of the forbidden
distance, including distances greater than 25. -/
theorem avoidance_projects_mod (A : Finset ℕ)
    (hper : ∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A)
    (d : ℕ)
    (havoid : ∀ n ∈ A, (n + d) % 78 ∉ A) :
    ∀ i ∈ support A, i + (⟨d % 26, Nat.mod_lt _ (by decide)⟩ : Fin 26) ∉ support A := by
  intro i hi hnext
  have hiA : i.val ∈ A := (Finset.mem_filter.mp hi).2
  have hnextA : (i.val+d)%78 ∈ A := by
    apply (mem_iff_support A hper (Nat.mod_lt _ (by decide))).mpr
    have he : (⟨((i.val+d)%78)%26, Nat.mod_lt _ (by decide)⟩ : Fin 26) =
        i + (⟨d%26, Nat.mod_lt _ (by decide)⟩ : Fin 26) := by
      apply Fin.ext
      simp only [Fin.val_add]
      omega
    rw [he]
    exact hnext
  exact havoid i.val hiA hnextA

end ClassicalSchur.ChargePeriod26Projection
