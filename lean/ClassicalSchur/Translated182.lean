import Mathlib

/-!
# Translated intersections in the 182-cycle

Task 50 in the main Schur numbers repository, from
`docs/audits/s6-early-witness-2026-12-17/translated182.md`. The hypotheses
here concern the three signed classes after projection. In particular the
two- and three-colour intersection bounds are inputs to the counting argument.
-/

namespace ClassicalSchur.Translated182

open Finset

/-- The cap on pair intersections from a third class of size `m`.
For `m ≤ 34` this is the original cap of 21. -/
def cap (m : ℕ) : ℕ := 720 / max 34 m

theorem cap_antitone : Antitone cap := by
  intro m n h
  exact Nat.div_le_div_left (max_le_max le_rfl h) (by omega)

theorem cap_le (m : ℕ) : cap m ≤ 21 :=
  (cap_antitone (Nat.zero_le m)).trans (by decide)

-- Enumerate a = 51,...,72 and b = 40,...,72. The third size is the
-- least one compatible with sum ≥ 152. No parity assumption is needed.
private def row (i j : ℕ) : Bool :=
  let a := 51 + i
  let b := 40 + j
  let c := 152 - a - b
  decide (b ≤ a → c ≤ b → a ≤ 30 + cap b + cap c →
    30 + 3 * cap c + cap a + cap b < a + b)

private theorem table :
    (List.range 22).all (fun i => (List.range 33).all (row i)) = true := by
  decide +kernel

/-- The two origin estimates are inconsistent with 152 or more good steps. -/
theorem size_bound {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b)
    (ha : a ≤ 30 + cap b + cap c)
    (hab' : 0 < b → a + b ≤ 30 + 3 * cap c + cap a + cap b) :
    a + b + c ≤ 151 := by
  by_contra! h
  have hmax : a ≤ 72 := by have := cap_le b; have := cap_le c; omega
  have hi := List.all_eq_true.mp table (a - 51) (List.mem_range.mpr (by omega))
  have hj := List.all_eq_true.mp hi (b - 40) (List.mem_range.mpr (by omega))
  unfold row at hj
  rw [show 51 + (a - 51) = a by omega, show 40 + (b - 40) = b by omega] at hj
  have hp := cap_antitone (show 152 - a - b ≤ c by omega)
  have := of_decide_eq_true hj hab (by omega) (by omega)
  have := hab' (by omega)
  omega

/-- Shift a class by `t` in the 182-cycle. -/
def shift (A : Finset (Fin 182)) (t : Fin 182) : Finset (Fin 182) :=
  univ.filter fun x => x - t ∈ A

@[simp] theorem mem_shift {x t : Fin 182} {A : Finset (Fin 182)} :
    x ∈ shift A t ↔ x - t ∈ A := by simp [shift]

@[simp] theorem shift_zero (A : Finset (Fin 182)) : shift A 0 = A := by
  ext
  simp

@[simp] theorem card_shift (A : Finset (Fin 182)) (t : Fin 182) :
    (shift A t).card = A.card := by
  unfold shift
  rw [card_filter]
  exact ((Equiv.subRight t).sum_comp (fun x => if x ∈ A then 1 else (0 : ℕ))).trans
    (by simp)

/-- Count incidences by the point and then by the translating element. -/
theorem total_overlap (X C : Finset (Fin 182)) :
    ∑ t, (X ∩ shift C t).card = X.card * C.card := by
  have h (t : Fin 182) : X ∩ shift C t = X.filter (fun x => x - t ∈ C) := by
    ext
    simp
  simp_rw [h, card_filter]
  rw [sum_comm]
  have he (x : Fin 182) : (∑ t, if x - t ∈ C then 1 else (0 : ℕ)) = C.card := by
    exact ((Equiv.subLeft x).sum_comp (fun y => if y ∈ C then 1 else (0 : ℕ))).trans
      (by simp)
  simp [he]

variable {A B C : Finset (Fin 182)}

/-- Bounds supplied by the four-colour and three-colour window arguments. -/
def PairBound (A B : Finset (Fin 182)) : Prop :=
  ∀ u v, (shift A u ∩ shift B v).card ≤ 21

def TripleBound (A B C : Finset (Fin 182)) : Prop :=
  ∀ u v t, (shift A u ∩ shift B v ∩ shift C t).card ≤ 4

/-- Only 180 third translates can meet a nonempty pair intersection. -/
theorem pair_mul_le (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (h : TripleBound A B C) (u v : Fin 182) :
    (shift A u ∩ shift B v).card * C.card ≤ 720 := by
  let X := shift A u ∩ shift B v
  by_cases he : X.Nonempty
  · obtain ⟨x, hx⟩ := he
    obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
    have huv : u ≠ v := by
      intro heq
      subst v
      exact disjoint_left.mp hab (mem_shift.mp hxA) (mem_shift.mp hxB)
    have hu : X ∩ shift C u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hyX, hyC⟩ := mem_inter.mp hy
      exact disjoint_left.mp hac (mem_shift.mp (mem_inter.mp hyX).1) (mem_shift.mp hyC)
    have hv : X ∩ shift C v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hyX, hyC⟩ := mem_inter.mp hy
      exact disjoint_left.mp hbc (mem_shift.mp (mem_inter.mp hyX).2) (mem_shift.mp hyC)
    let S := (univ.erase u).erase v
    have hS : S.card = 180 := by
      unfold S
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, mem_univ v⟩),
        card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
    change X.card * C.card ≤ 720
    rw [← total_overlap]
    calc
      _ = ∑ t ∈ S, (X ∩ shift C t).card := by
        symm
        apply sum_subset (subset_univ _)
        intro t _ ht
        simp [S] at ht
        by_cases htv : t = v
        · simp [htv, hv]
        · simp [ht htv, hu]
      _ ≤ ∑ _t ∈ S, 4 := sum_le_sum fun t _ => h u v t
      _ = 720 := by simp [hS]
  · change X.card * C.card ≤ 720
    simp [not_nonempty_iff_eq_empty.mp he]

/-- The uniform bound for the intersection of two shifted classes. -/
theorem pair_le_cap (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hp : PairBound A B) (ht : TripleBound A B C) (u v : Fin 182) :
    (shift A u ∩ shift B v).card ≤ cap C.card := by
  unfold cap
  rcases le_total C.card 34 with h | h
  · rw [max_eq_left h]
    exact hp u v
  · rw [max_eq_right h]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (pair_mul_le hab hac hbc ht u v)

/-- A projected majority class avoids its own differences. -/
def Free (A : Finset (Fin 182)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, y + x ∉ A

/-- Projected data needed for the counting step. -/
structure Classes (A B C : Finset (Fin 182)) : Prop where
  freeA : Free A
  freeB : Free B
  freeC : Free C
  disjAB : Disjoint A B
  disjAC : Disjoint A C
  disjBC : Disjoint B C
  pairAB : PairBound A B
  pairAC : PairBound A C
  pairBC : PairBound B C
  triple : TripleBound A B C

theorem PairBound.symm (h : PairBound A B) : PairBound B A := by
  intro u v
  rw [inter_comm]
  exact h v u

theorem Classes.swap (h : Classes A B C) : Classes B A C :=
  ⟨h.freeB, h.freeA, h.freeC, h.disjAB.symm, h.disjBC, h.disjAC,
    h.pairAB.symm, h.pairBC, h.pairAC, by
      intro u v t
      rw [inter_comm (shift B u)]
      exact h.triple v u t⟩

theorem Classes.swapLast (h : Classes A B C) : Classes A C B :=
  ⟨h.freeA, h.freeC, h.freeB, h.disjAC, h.disjAB, h.disjBC.symm,
    h.pairAC, h.pairAB, h.pairBC.symm, by
      intro u v t
      rw [inter_right_comm]
      exact h.triple u t v⟩

theorem Classes.capAB (h : Classes A B C) (u v : Fin 182) :
    (shift A u ∩ shift B v).card ≤ cap C.card :=
  pair_le_cap h.disjAB h.disjAC h.disjBC h.pairAB h.triple u v

/-- Translate a chosen point to zero and retain only steps outside the three classes. -/
def outside (A B C : Finset (Fin 182)) (x : Fin 182) :=
  shift A (-x) \ (A ∪ B ∪ C)

theorem Classes.origin (h : Classes A B C) {x : Fin 182} (hx : x ∈ A) :
    A.card ≤ (outside A B C x).card + cap C.card + cap B.card := by
  let X := shift A (-x)
  have ha : X ∩ A = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hyX, hyA⟩ := mem_inter.mp hy
    exact h.freeA x hx y hyA (by simpa [X] using hyX)
  have hb : (X ∩ B).card ≤ cap C.card := by simpa [X] using h.capAB (-x) 0
  have hc : (X ∩ C).card ≤ cap B.card := by simpa [X] using h.swapLast.capAB (-x) 0
  have ht := card_sdiff_add_card_inter X (A ∪ B ∪ C)
  rw [inter_union_distrib_left, inter_union_distrib_left, ha, empty_union,
    show X.card = A.card from card_shift _ _] at ht
  have := card_union_le (X ∩ B) (X ∩ C)
  change A.card ≤ (X \ (A ∪ B ∪ C)).card + cap C.card + cap B.card
  omega

/-- Align both origins. The two outside sets lie in the same complement,
and their intersection is contained in the intersection of the translates. -/
theorem Classes.shared_origin (h : Classes A B C) {x y : Fin 182} (hx : x ∈ A) (hy : y ∈ B) :
    A.card + B.card ≤ (A ∪ B ∪ C)ᶜ.card + 3 * cap C.card + cap A.card + cap B.card := by
  let X := outside A B C x
  let Y := outside B A C y
  have hu : X ∪ Y ⊆ (A ∪ B ∪ C)ᶜ := by
    intro z hz
    apply mem_compl.mpr
    rcases mem_union.mp hz with hX | hY
    · exact (mem_sdiff.mp hX).2
    · rw [union_comm A B]
      exact (mem_sdiff.mp hY).2
  have hi : X ∩ Y ⊆ shift A (-x) ∩ shift B (-y) := by
    intro z hz
    obtain ⟨hX, hY⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨(mem_sdiff.mp hX).1, (mem_sdiff.mp hY).1⟩
  have hub := card_le_card hu
  have hib := (card_le_card hi).trans (h.capAB (-x) (-y))
  have ha := h.origin hx
  have hb := h.swap.origin hy
  have := card_union_add_card_inter X Y
  change A.card ≤ X.card + _ + _ at ha
  change B.card ≤ Y.card + _ + _ at hb
  omega

theorem Classes.card_union (h : Classes A B C) :
    (A ∪ B ∪ C).card = A.card + B.card + C.card := by
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h.disjAC, h.disjBC⟩),
    card_union_of_disjoint h.disjAB]

private theorem Classes.ordered (h : Classes A B C)
    (hab : B.card ≤ A.card) (hbc : C.card ≤ B.card) :
    A.card + B.card + C.card ≤ 151 := by
  by_contra! ht
  have hd := card_add_card_compl (A ∪ B ∪ C)
  rw [h.card_union, Fintype.card_fin] at hd
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
  refine absurd (size_bound hab hbc ?_ ?_) (by omega)
  · have hsub : outside A B C x ⊆ (A ∪ B ∪ C)ᶜ :=
      fun _ hz => mem_compl.mpr (mem_sdiff.mp hz).2
    have := card_le_card hsub
    have := h.origin hx
    omega
  · intro hb
    obtain ⟨y, hy⟩ := card_pos.mp hb
    have := h.shared_origin hx hy
    omega

/-- The translated bounds force at most 151 good signed steps, even without
sign symmetry. -/
theorem Classes.card_le (h : Classes A B C) : A.card + B.card + C.card ≤ 151 := by
  rcases le_total B.card A.card with hab | hba
  · rcases le_total C.card B.card with hbc | hcb
    · exact h.ordered hab hbc
    rcases le_total C.card A.card with hac | hca
    · have := h.swapLast.ordered hac hcb
      omega
    · have := h.swapLast.swap.ordered hca hab
      omega
  · rcases le_total C.card A.card with hac | hca
    · have := h.swap.ordered hba hac
      omega
    rcases le_total C.card B.card with hbc | hcb
    · have := h.swap.swapLast.ordered hbc hca
      omega
    · have := h.swap.swapLast.swap.ordered hcb hba
      omega

/-- Represent each noncentral sign pair by its member in 1,...,90.
Both signs have to be absent from the union of good steps. -/
def deficientPairs (S : Finset (Fin 182)) : Finset (Fin 182) :=
  univ.filter fun x => 0 < x.val ∧ x.val < 91 ∧ x ∉ S ∧ -x ∉ S

theorem missing_steps {S : Finset (Fin 182)} (hs : ∀ x ∈ S, -x ∈ S) :
    Sᶜ.card ≤ 2 + 2 * (deficientPairs S).card := by
  let D := deficientPairs S
  let F : Finset (Fin 182) := {0, 91}
  have hsub : Sᶜ ⊆ F ∪ (D ∪ D.image Neg.neg) := by
    intro x hx
    have hx' := mem_compl.mp hx
    have hnx : -x ∉ S := by
      intro hm
      exact hx' (by simpa using hs (-x) hm)
    by_cases hf : x ∈ F
    · exact mem_union_left _ hf
    have h0 : x.val ≠ 0 := fun e => hf (by rw [show x = 0 from Fin.ext e]; simp [F])
    have h91 : x.val ≠ 91 := fun e => hf (by rw [show x = 91 from Fin.ext e]; simp [F])
    apply mem_union_right
    rcases lt_or_ge x.val 91 with hl | hl
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ x, by omega, hl, hx', hnx⟩)
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨-x, mem_filter.mpr ⟨mem_univ _, ?_, ?_, hnx, by simpa using hx'⟩, neg_neg x⟩
      all_goals
        rw [Fin.val_neg, ite_eq_right (show x ≠ 0 from fun e => h0 (congrArg Fin.val e))]
        omega
  have hf : F.card = 2 := by decide
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  have hi := card_union_le D (D.image Neg.neg)
  have him : (D.image Neg.neg).card ≤ D.card := card_image_le
  change Sᶜ.card ≤ 2 + 2 * D.card
  omega

/-- At least fifteen noncentral sign pairs are deficient in any signed
three-class projection with the stated intersection and difference bounds. -/
theorem Classes.fifteen (h : Classes A B C) (hs : ∀ x ∈ A ∪ B ∪ C, -x ∈ A ∪ B ∪ C) :
    15 ≤ (deficientPairs (A ∪ B ∪ C)).card := by
  have hd := card_add_card_compl (A ∪ B ∪ C)
  rw [h.card_union, Fintype.card_fin] at hd
  have := h.card_le
  have := missing_steps hs
  omega

end ClassicalSchur.Translated182
