import ClassicalSchur.FiniteFieldDFTOptimized
namespace ClassicalSchur.FiniteFieldDFT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wave_period26 : ∀ (k n : I), k.val % 3 = 0 →
    inverseWave k n = inverseWave k ⟨n.val % 26, by omega⟩ := by
  unfold inverseWave
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wave_period3 : ∀ (k n : I), (k.val = 26 ∨ k.val = 52) →
    inverseWave k n = inverseWave k ⟨n.val % 3, by omega⟩ := by
  unfold inverseWave
  decide

def part26 (f : I → F) (i : Fin 26) : F :=
  (78 : F)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : I => k.val % 3 = 0),
    transform f k * inverseWave k ⟨i.val, by omega⟩

def part3 (f : I → F) (i : Fin 3) : F :=
  (78 : F)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : I => k.val % 3 ≠ 0),
    transform f k * inverseWave k ⟨i.val, by omega⟩

theorem support_decomposition (f : I → F)
    (hs : ∀ k : I, transform f k ≠ 0 → k.val % 3 = 0 ∨ k.val = 26 ∨ k.val = 52)
    (n : I) : f n = part26 f ⟨n.val % 26, by omega⟩ + part3 f ⟨n.val % 3, by omega⟩ := by
  rw [← inversion_fast f n]
  unfold part26 part3
  rw [← mul_add]
  apply congrArg
  have hA : (∑ k ∈ Finset.univ.filter (fun k : I => k.val % 3 = 0),
      transform f k * inverseWave k ⟨n.val % 26, by omega⟩) =
      ∑ k ∈ Finset.univ.filter (fun k : I => k.val % 3 = 0),
      transform f k * inverseWave k n := by
    apply Finset.sum_congr rfl
    intro k hk
    have h3 := (Finset.mem_filter.mp hk).2
    rw [wave_period26 k n h3]
  have hB : (∑ k ∈ Finset.univ.filter (fun k : I => k.val % 3 ≠ 0),
      transform f k * inverseWave k ⟨n.val % 3, by omega⟩) =
      ∑ k ∈ Finset.univ.filter (fun k : I => k.val % 3 ≠ 0),
      transform f k * inverseWave k n := by
    apply Finset.sum_congr rfl
    intro k hk
    have h3 := (Finset.mem_filter.mp hk).2
    by_cases hz : transform f k = 0
    · simp [hz]
    · have hex : k.val = 26 ∨ k.val = 52 := (hs k hz).resolve_left h3
      rw [wave_period3 k n hex]
  rw [hA, hB, Finset.sum_filter_add_sum_filter_not]
end ClassicalSchur.FiniteFieldDFT
