import ClassicalSchur.Translated182

/-!
# Destinations and equal differences in the 182-cycle

Task 62 of `docs/classical-schur-s6/universal-obstruction.md`, following
`docs/audits/s6-early-witness-2026-12-17/destination182.md` in the main
Schur numbers repository. Count arrivals in the largest class. This permits
arbitrary class parities and only requires sign symmetry of the union when
passing from missing steps to sign pairs. The projected intersection bounds
are inputs, as in task 50.
-/

namespace ClassicalSchur.Translated182

open Finset

private abbrev G := Fin 182
variable {A B C : Finset G}

/-- Number of points in the source whose translate by `t` lands in the target. -/
def hits (X Y : Finset G) (t : G) := (Y ∩ shift X t).card

theorem hits_sum (X Y : Finset G) (t : G) :
    hits X Y t = ∑ x ∈ X, if x + t ∈ Y then 1 else 0 := by
  rw [← card_filter]
  apply card_bij' (fun y _ => y - t) (fun x _ => x + t)
  · intro y hy
    obtain ⟨hy, hx⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨mem_shift.mp hx, by simpa using hy⟩
  · intro x hx
    obtain ⟨hx, hy⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨hy, by simpa using hx⟩
  · simp
  · simp

theorem hits_le (X Y : Finset G) (t : G) : hits X Y t ≤ Y.card :=
  card_le_card inter_subset_left

private theorem weighted (X Y : Finset G) (f : G → ℕ) :
    ∑ t, hits X Y t * f t = ∑ x ∈ X, ∑ y ∈ Y, f (y - x) := by
  simp_rw [hits_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have he := Equiv.sum_comp (Equiv.addLeft x)
    (fun y => if y ∈ Y then f (y - x) else 0)
  simpa [ite_mul, ← sum_filter] using he

/-- Reindex equal differences using `c + (b - a) = b + (c - a)`. -/
theorem equal_differences (A B : Finset G) :
    ∑ t, hits A A t * hits B B t = ∑ t, hits A B t * hits A B t := by
  rw [weighted, weighted]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [hits_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [show y + (z - x) = z + (y - x) by abel]

/-- Total arrivals in `Y` from `X` over the steps in `T`. -/
def arrivals (T X Y : Finset G) := ∑ t ∈ T, hits X Y t

theorem arrivals_swap (T X Y : Finset G) : arrivals T X Y = arrivals X T Y := by
  unfold arrivals
  simp_rw [hits_sum]
  rw [sum_comm]
  simp_rw [add_comm]

theorem Classes.arrivals_union (h : Classes A B C) (X Y : Finset G) :
    arrivals (A ∪ B ∪ C) X Y = arrivals A X Y + arrivals B X Y + arrivals C X Y := by
  unfold arrivals
  rw [sum_union (disjoint_union_left.mpr ⟨h.disjAC, h.disjBC⟩), sum_union h.disjAB]

theorem Classes.arrivals_sources (h : Classes A B C) (T Y : Finset G) :
    arrivals T (A ∪ B ∪ C) Y = arrivals T A Y + arrivals T B Y + arrivals T C Y := by
  rw [arrivals_swap, h.arrivals_union, arrivals_swap A, arrivals_swap B, arrivals_swap C]

theorem Classes.arrivals_free (h : Classes A B C) : arrivals A A A = 0 := by
  apply sum_eq_zero
  intro t ht
  rw [hits_sum]
  exact sum_eq_zero fun x hx => ite_eq_right (h.freeA t ht x hx)

theorem Classes.arrivals_cap (h : Classes A B C) (T : Finset G) :
    arrivals T B A ≤ T.card * cap C.card := by
  calc
    _ ≤ ∑ _t ∈ T, cap C.card := sum_le_sum fun t _ => by
      simpa [hits] using h.capAB 0 t
    _ = _ := by simp

/-- Each exceptional step accounts for at most one arrival per target point. -/
theorem arrivals_lower (S A : Finset G) :
    S.card * A.card ≤ arrivals S S A + Sᶜ.card * A.card := by
  have hh : arrivals S S A + arrivals Sᶜ S A = A.card * S.card :=
    (sum_add_sum_compl S (hits S A)).trans (total_overlap A S)
  rw [mul_comm, ← hh]
  exact Nat.add_le_add_left ((sum_le_sum (s := Sᶜ) fun t _ => hits_le S A t).trans
    (by simp)) _

/-- The destination bound for an arbitrary number of good steps. -/
theorem Classes.destination (h : Classes A B C) :
    (A ∪ B ∪ C).card * A.card ≤
      ((A ∪ B ∪ C).card + A.card) * (cap B.card + cap C.card) +
        (A ∪ B ∪ C)ᶜ.card * A.card := by
  let S := A ∪ B ∪ C
  have h1 := arrivals_lower S A
  rw [h.arrivals_sources, arrivals_swap S A, h.arrivals_sources, h.arrivals_free] at h1
  have := h.arrivals_cap S
  have := h.swapLast.arrivals_cap S
  have := h.arrivals_cap A
  have := h.swapLast.arrivals_cap A
  change S.card * A.card ≤ (S.card + A.card) * _ + Sᶜ.card * A.card
  rw [add_mul, mul_add, mul_add]
  omega

-- Enumerate all sizes, including odd ones. For fixed a,b it suffices to test
-- the smallest possible c because the cap is antitone.
private def destinationRow (i j : ℕ) : Bool :=
  let a := 50 + i
  let b := 38 + j
  let c := 150 - a - b
  decide (b ≤ a → c ≤ b → 118 * a ≤ (150 + a) * (cap b + cap c) →
    a = 58 ∧ b = 58)

private theorem destinationTable :
    (List.range 25).all (fun i => (List.range 37).all (destinationRow i)) = true := by
  decide +kernel

/-- The only ordered triple surviving the destination bound at size 150 or 151. -/
theorem destination_sizes {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b)
    (hlo : 150 ≤ a + b + c) (hhi : a + b + c ≤ 151) (ha : a ≤ 74)
    (h : (a + b + c) * a ≤ (a + b + c + a) * (cap b + cap c) +
      (182 - (a + b + c)) * a) :
    a = 58 ∧ b = 58 ∧ c = 34 := by
  have hp : cap b + cap c ≤ 42 := by have := cap_le b; have := cap_le c; omega
  have h₁ : 118 * a ≤ (150 + a) * (cap b + cap c) := by
    rcases show a + b + c = 150 ∨ a + b + c = 151 by omega with he | he
    · rw [he, show 182 - 150 = 32 by decide] at h
      omega
    · rw [he, show 182 - 151 = 31 by decide,
        show 151 + a = 150 + a + 1 by omega, add_mul, one_mul] at h
      omega
  have hi := List.all_eq_true.mp destinationTable (a - 50) (List.mem_range.mpr (by omega))
  have hj := List.all_eq_true.mp hi (b - 38) (List.mem_range.mpr (by omega))
  unfold destinationRow at hj
  rw [show 50 + (a - 50) = a by omega, show 38 + (b - 38) = b by omega] at hj
  have hm := cap_antitone (show 150 - a - b ≤ c by omega)
  obtain ⟨rfl, rfl⟩ := of_decide_eq_true hj hab (by omega)
    (h₁.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hm _)))
  refine ⟨rfl, rfl, ?_⟩
  by_contra! hn
  have hc : cap c ≤ 20 := (cap_antitone (show 35 ≤ c by omega)).trans (by decide)
  rw [show cap 58 = 12 by decide] at h₁
  omega

section Survivor

private theorem Classes.survivor_bounds (h : Classes A B C)
    (ha : A.card = 58) (hb : B.card = 58) (hc : C.card = 34) :
    1450 ≤ arrivals (A ∪ B ∪ C)ᶜ A A ∧ 1798 ≤ arrivals C (A ∪ B ∪ C) A := by
  have hs : (A ∪ B ∪ C).card = 150 := by rw [h.card_union, ha, hb, hc]
  have he := card_add_card_compl (A ∪ B ∪ C)
  rw [hs, Fintype.card_fin] at he
  have ht := arrivals_lower (A ∪ B ∪ C) A
  rw [hs, show (A ∪ B ∪ C)ᶜ.card = 32 by omega, ha, h.arrivals_union,
    h.arrivals_sources A, h.arrivals_sources B, h.arrivals_free,
    arrivals_swap B A] at ht
  have hr : arrivals (A ∪ B ∪ C) A A + arrivals (A ∪ B ∪ C)ᶜ A A =
      A.card * A.card :=
    (sum_add_sum_compl (A ∪ B ∪ C) (hits A A)).trans (total_overlap A A)
  rw [h.arrivals_union, h.arrivals_free, arrivals_swap B A, arrivals_swap C A, ha] at hr
  have hAB := h.arrivals_cap A
  have hBB := h.arrivals_cap B
  have hAC := h.swapLast.arrivals_cap A
  have hBC := h.swapLast.arrivals_cap B
  rw [ha, hc, show cap 34 = 21 by decide] at hAB
  rw [hb, hc, show cap 34 = 21 by decide] at hBB
  rw [ha, hb, show cap 58 = 12 by decide] at hAC
  rw [hb, show cap 58 = 12 by decide] at hBC
  omega

private theorem Classes.truncated (h : Classes A B C)
    (ha : A.card = 58) (hb : B.card = 58) (hc : C.card = 34) :
    676 ≤ ∑ t ∈ C, min (hits A A t) 25 := by
  have ht := (h.survivor_bounds ha hb hc).2
  rw [h.arrivals_sources] at ht
  have hle : ∀ t ∈ C, hits A A t + hits B A t + hits C A t ≤ min (hits A A t) 25 + 33 := by
    intro t _
    have h1 : hits B A t ≤ 21 := by simpa [hits, hc, show cap 34 = 21 by decide] using h.capAB 0 t
    have h2 : hits C A t ≤ 12 := by
      simpa [hits, hb, show cap 58 = 12 by decide] using h.swapLast.capAB 0 t
    have he := h.arrivals_sources {t} A
    simp only [arrivals, sum_singleton] at he
    have := hits_le (A ∪ B ∪ C) A t
    omega
  have := sum_le_sum hle
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hc] at this
  unfold arrivals at ht
  omega

/-- Lower-bound a sum of products by truncating both factors at `m`. -/
private theorem truncated_product (S : Finset G) (f g : G → ℕ) (m : ℕ) :
    m * ((∑ t ∈ S, min (f t) m) + ∑ t ∈ S, min (g t) m) ≤
      (∑ t ∈ S, f t * g t) + S.card * (m * m) := by
  have h (t : G) (_ : t ∈ S) :
      m * (min (f t) m + min (g t) m) ≤ f t * g t + m * m := by
    have h₁ := min_le_right (f t) m
    have h₂ := min_le_right (g t) m
    have h₃ := Nat.mul_le_mul (min_le_left (f t) m) (min_le_left (g t) m)
    nlinarith
  have hs := sum_le_sum h
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at hs
  exact hs

theorem Classes.energy_upper (h : Classes A B C) :
    ∑ t, hits A A t * hits B B t ≤ A.card * B.card * cap C.card := by
  rw [equal_differences]
  calc
    _ ≤ ∑ t, hits A B t * cap C.card := by
      refine sum_le_sum fun t _ => Nat.mul_le_mul_left _ ?_
      simpa [hits] using h.swap.capAB 0 t
    _ = _ := by rw [← sum_mul, show ∑ t, hits A B t = B.card * A.card from total_overlap B A,
      mul_comm B.card]

/-- Exclude the single surviving triple by counting equal differences on
the exceptions and the smallest class separately. -/
theorem Classes.exclude_survivor (h : Classes A B C)
    (ha : A.card = 58) (hb : B.card = 58) (hc : C.card = 34) : False := by
  let E := (A ∪ B ∪ C)ᶜ
  have he : E.card = 32 := by
    have := card_add_card_compl (A ∪ B ∪ C)
    rw [h.card_union, ha, hb, hc, Fintype.card_fin] at this
    unfold E
    omega
  have hE := truncated_product E (hits A A) (hits B B) 58
  have hAE := (h.survivor_bounds ha hb hc).1
  have hBE := (h.swap.survivor_bounds hb ha hc).1
  rw [union_comm B A] at hBE
  have h1 (t : G) : hits A A t ≤ 58 := (hits_le _ _ _).trans_eq ha
  have h2 (t : G) : hits B B t ≤ 58 := (hits_le _ _ _).trans_eq hb
  simp only [min_eq_left (h1 _), min_eq_left (h2 _), he] at hE
  have hC := truncated_product C (hits A A) (hits B B) 25
  rw [hc] at hC
  have hAC := h.truncated ha hb hc
  have hBC := h.swap.truncated hb ha hc
  have hu := h.energy_upper
  rw [ha, hb, hc, show cap 34 = 21 by decide] at hu
  have hd : Disjoint E C := disjoint_left.mpr fun _ ht htc =>
    mem_compl.mp ht (mem_union_right _ htc)
  have hl := sum_le_sum_of_subset (f := fun t => hits A A t * hits B B t)
    (subset_univ (E ∪ C))
  rw [sum_union hd] at hl
  unfold arrivals at hAE hBE
  unfold E at hE hl
  omega

end Survivor

private theorem Classes.ordered_destination (h : Classes A B C)
    (hab : B.card ≤ A.card) (hbc : C.card ≤ B.card) :
    A.card + B.card + C.card ≤ 149 := by
  by_contra! hn
  have he := card_add_card_compl (A ∪ B ∪ C)
  rw [h.card_union, Fintype.card_fin] at he
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have hsub : outside A B C x ⊆ (A ∪ B ∪ C)ᶜ :=
    fun _ hz => mem_compl.mpr (mem_sdiff.mp hz).2
  have ha : A.card ≤ 74 := by
    have := card_le_card hsub
    have := h.origin hx
    have := cap_le B.card
    have := cap_le C.card
    omega
  have ht := h.destination
  rw [h.card_union, show (A ∪ B ∪ C)ᶜ.card = 182 - (A.card + B.card + C.card) by omega] at ht
  obtain ⟨h₁,h₂,h₃⟩ := destination_sizes hab hbc hn h.card_le ha ht
  exact h.exclude_survivor h₁ h₂ h₃

/-- At most 149 projected good steps. No sign symmetry is required here. -/
theorem Classes.card_le_149 (h : Classes A B C) : A.card + B.card + C.card ≤ 149 := by
  rcases le_total B.card A.card with hab | hba
  · rcases le_total C.card B.card with hbc | hcb
    · exact h.ordered_destination hab hbc
    rcases le_total C.card A.card with hac | hca
    · have := h.swapLast.ordered_destination hac hcb
      omega
    · have := h.swapLast.swap.ordered_destination hca hab
      omega
  · rcases le_total C.card A.card with hac | hca
    · have := h.swap.ordered_destination hba hac
      omega
    rcases le_total C.card B.card with hbc | hcb
    · have := h.swap.swapLast.ordered_destination hbc hca
      omega
    · have := h.swap.swapLast.swap.ordered_destination hcb hba
      omega

/-- Sixteen noncentral sign pairs are deficient in a signed projection
satisfying the three-class hypotheses. -/
theorem Classes.sixteen (h : Classes A B C) (hs : ∀ x ∈ A ∪ B ∪ C, -x ∈ A ∪ B ∪ C) :
    16 ≤ (deficientPairs (A ∪ B ∪ C)).card := by
  have hd := card_add_card_compl (A ∪ B ∪ C)
  rw [h.card_union, Fintype.card_fin] at hd
  have := h.card_le_149
  have := missing_steps hs
  omega

end ClassicalSchur.Translated182
