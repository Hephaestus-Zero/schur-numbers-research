import ClassicalSchur.TranslationChargeMasks

/-! A sixteen-point witness in every nonempty 3-periodic subset of the
78-cycle. The connection between the cycle-triangle condition and a given
Schur colouring's C-triangles remains an explicit hypothesis. -/

namespace ClassicalSchur.ChargePeriodThree

/-- Three consecutive positions along the step-33 cycle are forbidden. -/
def StepClean (s : Finset ℕ) : Prop :=
  ∀ x ∈ Finset.range 78, x ∈ s → (x+33)%78 ∈ s → (x+66)%78 ∉ s

instance (s : Finset ℕ) : Decidable (StepClean s) := by
  unfold StepClean
  infer_instance

/-- Select positions 3i and 3i+1 for 0 ≤ i < 8 on the step-33 cycle. -/
def witness (r : ℕ) : Finset ℕ :=
  ((Finset.range 8).product ({0,1} : Finset ℕ)).image
    fun p => (r + 33 * (3*p.1+p.2)) % 78

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_check : ∀ r ∈ Finset.range 3,
    (witness r).card = 16 ∧ StepClean (witness r) ∧
    ∀ x ∈ witness r, x < 78 ∧ x % 3 = r := by decide

/-- Every index in the same residue class as r belongs to a 3-periodic set
if r itself does. -/
theorem periodic_at (A : Finset ℕ)
    (hp : ∀ n : ℕ, (n+3)%78 ∈ A ↔ n%78 ∈ A)
    (r : ℕ) (hr : r < 3) (k : ℕ) :
    (r+3*k)%78 ∈ A ↔ r ∈ A := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt (by omega : r < 78)]
  | succ k ih =>
    have h := hp (r+3*k)
    have he : r+3*(k+1) = (r+3*k)+3 := by omega
    rw [he]
    exact h.trans ih

/-- A nonempty periodic set contains the checked sixteen-point clean witness. -/
theorem contains_witness (A : Finset ℕ) (hA : A ⊆ Finset.range 78)
    (hp : ∀ n : ℕ, (n+3)%78 ∈ A ↔ n%78 ∈ A)
    (hne : A.Nonempty) :
    ∃ w ⊆ A, w.card = 16 ∧ StepClean w := by
  obtain ⟨a, ha⟩ := hne
  have ha78 : a < 78 := Finset.mem_range.mp (hA ha)
  let r := a % 3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have haeq : a = r + 3 * (a / 3) := by dsimp [r]; omega
  have har : r ∈ A := by
    have h := periodic_at A hp r hr (a / 3)
    rw [← haeq, Nat.mod_eq_of_lt ha78] at h
    exact h.mp ha
  refine ⟨witness r, ?_, (witness_check r (Finset.mem_range.mpr hr)).1,
    (witness_check r (Finset.mem_range.mpr hr)).2.1⟩
  intro x hx
  have hxprop := (witness_check r (Finset.mem_range.mpr hr)).2.2 x hx
  have hx_eq : x = r + 3 * (x / 3) := by omega
  have h := periodic_at A hp r hr (x / 3)
  rw [← hx_eq, Nat.mod_eq_of_lt hxprop.1] at h
  exact h.mpr har

/-- Any cap on all cycle-clean subsets of a nonempty periodic row is at
least 16; this does not assert that cycle-clean means C-clean. -/
theorem clean_cap_ge_sixteen (A : Finset ℕ) (j : ℕ)
    (hA : A ⊆ Finset.range 78)
    (hp : ∀ n : ℕ, (n+3)%78 ∈ A ↔ n%78 ∈ A)
    (hne : A.Nonempty)
    (hcap : ∀ w ⊆ A, StepClean w → w.card ≤ j) : 16 ≤ j := by
  obtain ⟨w, hw, hc, hclean⟩ := contains_witness A hA hp hne
  simpa [hc] using hcap w hw hclean

def periodicPattern (b₀ b₁ b₂ : Bool) : Finset ℕ :=
  (Finset.range 78).filter fun x =>
    if x % 3 = 0 then b₀ else if x % 3 = 1 then b₁ else b₂

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem periodic_pattern_check : ∀ b₀ b₁ b₂ : Bool,
    (periodicPattern b₀ b₁ b₂).card ≤ 39 →
    (periodicPattern b₀ b₁ b₂).Nonempty →
    (periodicPattern b₀ b₁ b₂).card = 26 ∧
    (ClassicalSchur.TranslationChargeMasks.fullColumns (periodicPattern b₀ b₁ b₂)).card = 0 := by decide

/-- A nonempty 3-periodic row of size at most 39 has 26 sites and no
full columns. -/
theorem periodic_size (A : Finset ℕ) (hA : A ⊆ Finset.range 78)
    (hp : ∀ n : ℕ, (n+3)%78 ∈ A ↔ n%78 ∈ A)
    (hne : A.Nonempty) (hsize : A.card ≤ 39) :
    A.card = 26 ∧ (ClassicalSchur.TranslationChargeMasks.fullColumns A).card = 0 := by
  classical
  have hmem : ∀ x < 78, x ∈ A ↔ x % 3 ∈ A := by
    intro x hx
    have hx_eq : x = x % 3 + 3 * (x / 3) := by omega
    have h := periodic_at A hp (x % 3) (Nat.mod_lt _ (by decide)) (x / 3)
    rw [← hx_eq, Nat.mod_eq_of_lt hx] at h
    exact h
  let p := periodicPattern (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (2 ∈ A))
  have hAp : A = p := by
    ext x
    by_cases hx : x < 78
    · rw [hmem x hx]
      have hr : x % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases h : x % 3 <;> simp [p, periodicPattern, hx, h]
    · have hn : x ∉ A := by intro hi; exact hx (Finset.mem_range.mp (hA hi))
      simp [p, periodicPattern, hx, hn]
  have h := periodic_pattern_check (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (2 ∈ A))
  change p.card ≤ 39 → p.Nonempty → p.card = 26 ∧
    (ClassicalSchur.TranslationChargeMasks.fullColumns p).card = 0 at h
  rw [← hAp] at h
  exact h hsize hne

/-- Tight charge and the row-size bound force a 14-unit cap, whereas
the cycle-clean witness needs 16. The clean-cap hypothesis connects the
step-33 triangle model to the application. -/
theorem tight_impossible (A : Finset ℕ) (j : ℕ)
    (hA : A ⊆ Finset.range 78)
    (hp : ∀ n : ℕ, (n+3)%78 ∈ A ↔ n%78 ∈ A)
    (hne : A.Nonempty) (hsize : A.card ≤ 39)
    (htight : 7 * A.card = 13 * j +
      5 * (ClassicalSchur.TranslationChargeMasks.fullColumns A).card)
    (hcap : ∀ w ⊆ A, StepClean w → w.card ≤ j) : False := by
  obtain ⟨hn, hf⟩ := periodic_size A hA hp hne hsize
  have hj := clean_cap_ge_sixteen A j hA hp hne hcap
  omega

end ClassicalSchur.ChargePeriodThree
