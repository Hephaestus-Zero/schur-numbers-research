import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Seven starts in one row

The graph argument from “Intersections of shifted exterior colours”, § “Seven
starts in one row” (2026-12-17), task 13 of the S(6) universal obstruction.
The vertices can include the internal reserve. The hypotheses on a particular
pair of masks must be checked separately.
-/

namespace ClassicalSchur.SevenStarts

open Finset

variable {α ρ : Type*} {V : Finset α} {row : α → ρ} {edge : α → α → Bool}

/-- The diagonal of the edge colouring is irrelevant. -/
def Clique (edge : α → α → Bool) (q : Bool) (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → edge x y = q

/-- Conditions only on the selected vertices. The four-clique and disjoint
triangle exclusions are local to a single row. -/
structure Conditions (V : Finset α) (row : α → ρ) (edge : α → α → Bool) : Prop where
  symm : ∀ x ∈ V, ∀ y ∈ V, edge x y = edge y x
  triangle : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z →
    edge x y = edge x z → edge x y = edge y z → row x = row y ∧ row x = row z
  noFour : ∀ A ⊆ V, ∀ r, (∀ x ∈ A, row x = r) → ∀ q, Clique edge q A → A.card ≤ 3
  noPair : ∀ A ⊆ V, ∀ B ⊆ V, ∀ r, (∀ x ∈ A, row x = r) → (∀ x ∈ B, row x = r) →
    A.card = 3 → B.card = 3 → Disjoint A B → ∀ q, Clique edge q A → Clique edge (!q) B → False

private theorem flip {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem incompatible {A : Finset α} {q : Bool}
    (hc : Clique edge q A) (hd : Clique edge (!q) A) : A.card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra h
  have he := (hc x hx y hy h).symm.trans (hd x hx y hy h)
  cases q <;> contradiction

/-- The pigeonhole argument for the two-colour triangle bound, on arbitrary vertices. -/
private theorem large_clique (h : Conditions V row edge) (hV : 6 ≤ V.card) :
    ∃ A ⊆ V, ∃ q, 3 ≤ A.card ∧ Clique edge q A := by
  classical
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < V.card by omega)
  have hs : ∃ q, 3 ≤ ((V.erase u).filter fun x => edge u x = q).card := by
    have hsplit := card_filter_add_card_filter_not (s := V.erase u) fun x => edge u x = true
    simp only [Bool.not_eq_true] at hsplit
    have := card_erase_add_one hu
    by_cases ht : 3 ≤ ((V.erase u).filter fun x => edge u x = true).card
    · exact ⟨true, ht⟩
    · exact ⟨false, by omega⟩
  obtain ⟨q, hq⟩ := hs
  let A := (V.erase u).filter fun x => edge u x = q
  have ha : ∀ x ∈ A, x ≠ u ∧ x ∈ V ∧ edge u x = q := by
    simp only [A, mem_filter, mem_erase]
    exact fun _ hx => ⟨hx.1.1, hx.1.2, hx.2⟩
  by_cases hc : Clique edge (!q) A
  · exact ⟨A, fun x hx => (ha x hx).2.1, !q, hq, hc⟩
  unfold Clique at hc
  push Not at hc
  obtain ⟨x, hx, y, hy, hxy, he⟩ := hc
  obtain ⟨hxu, hxV, hux⟩ := ha x hx
  obtain ⟨hyu, hyV, huy⟩ := ha y hy
  have hcol : edge x y = q := by simpa using flip he
  refine ⟨{u, x, y}, insert_subset hu (insert_subset hxV (singleton_subset_iff.mpr hyV)), q, ?_, ?_⟩
  · simp [Ne.symm hxu, Ne.symm hyu, hxy]
  · have hxu' := h.symm x hxV u hu
    have hyu' := h.symm y hyV u hu
    have hyx' := h.symm y hyV x hxV
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    grind

private theorem clique_row (h : Conditions V row edge) {A : Finset α} {q : Bool}
    (hA : A ⊆ V) (hc : Clique edge q A) (ha : 3 ≤ A.card) :
    ∃ r, ∀ x ∈ A, row x = r := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
  refine ⟨row x, ?_⟩
  intro y hy
  by_cases hxy : x = y
  · rw [hxy]
  classical
  have hcard : ({x, y} : Finset α).card < A.card := by simp [hxy]; omega
  obtain ⟨z, hz, hn⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_insert, mem_singleton, not_or] at hn
  have e := hc x hx y hy hxy
  exact (h.triangle x (hA hx) y (hA hy) z (hA hz) hxy (Ne.symm hn.1) (Ne.symm hn.2)
    (e.trans (hc x hx z hz (Ne.symm hn.1)).symm) (e.trans (hc y hy z hz (Ne.symm hn.2)).symm)).1.symm

private theorem clique_bound (h : Conditions V row edge) {A : Finset α} {q : Bool}
    (hA : A ⊆ V) (hc : Clique edge q A) : A.card ≤ 3 := by
  by_contra! ha
  obtain ⟨r, hr⟩ := clique_row h hA hc (by omega)
  exact (h.noFour A hA r hr q hc).not_gt ha

/-- One colour neighbourhood across a cut between rows is a clique
in the other colour. -/
private theorem across (h : Conditions V row edge) {A : Finset α} {u : α} {q : Bool}
    (hA : A ⊆ V) (hu : u ∈ V) (hrow : ∀ x ∈ A, row u ≠ row x)
    (he : ∀ x ∈ A, edge u x = q) : Clique edge (!q) A := by
  intro x hx y hy hxy
  apply flip
  intro hxyq
  exact hrow x hx (h.triangle u hu x (hA hx) y (hA hy)
    (fun e => hrow x hx (congrArg row e)) (fun e => hrow y hy (congrArg row e)) hxy
    ((he x hx).trans (he y hy).symm) ((he x hx).trans hxyq.symm)).1

/-- Two vertices outside a monochromatic triangle have a common neighbour
in it in the other colour. This forces the colour of their mutual edge. -/
private theorem outside_clique (h : Conditions V row edge) {A B : Finset α} {q : Bool}
    (hA : A ⊆ V) (hB : B ⊆ V) (hcut : ∀ u ∈ B, ∀ x ∈ A, row u ≠ row x)
    (hc : Clique edge q A) (ha : 3 ≤ A.card) : Clique edge q B := by
  classical
  let N := fun u => A.filter fun x => edge u x = q
  have small : ∀ u ∈ B, (N u).card ≤ 1 := by
    intro u hu
    have hs : N u ⊆ A := filter_subset _ _
    exact incompatible (fun x hx y hy => hc x (hs hx) y (hs hy))
      (across h (Subset.trans hs hA) (hB hu) (fun x hx => hcut u hu x (hs hx))
        (fun _ hx => (mem_filter.mp hx).2))
  intro u hu v hv huv
  have hs : (N u ∪ N v).card < A.card :=
    lt_of_le_of_lt (card_union_le _ _) (by have := small u hu; have := small v hv; omega)
  obtain ⟨x, hx, hn⟩ := exists_mem_notMem_of_card_lt_card hs
  simp only [N, mem_union, mem_filter, hx, true_and, not_or] at hn
  have he : ∀ w ∈ ({u, v} : Finset α), edge x w = !q := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact (h.symm x (hA hx) w (hB hu)).trans (flip hn.1)
    · obtain rfl := mem_singleton.mp hw
      exact (h.symm x (hA hx) w (hB hv)).trans (flip hn.2)
  have hsB : ({u, v} : Finset α) ⊆ B := insert_subset hu (singleton_subset_iff.mpr hv)
  have hd := across h (Subset.trans hsB hB) (hA hx)
    (fun w hw => Ne.symm (hcut w (hsB hw) x hx)) he
  simpa using hd u (by simp) v (by simp) huv

/-- A pair outside the row leaves room for at most four vertices in it.
Its two endpoints cannot share a neighbour of the colour of their edge. -/
private theorem pair_bound (h : Conditions V row edge) {A : Finset α} {u v : α}
    (hA : A ⊆ V) (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v)
    (hur : ∀ x ∈ A, row u ≠ row x) (hvr : ∀ x ∈ A, row v ≠ row x) : A.card ≤ 4 := by
  let q := edge u v
  let N := A.filter fun x => edge u x = q
  let M := A.filter fun x => ¬edge u x = q
  have hn : N ⊆ A := filter_subset _ _
  have hm : M ⊆ A := filter_subset _ _
  have hn' := Subset.trans hn hA
  have hm' := Subset.trans hm hA
  have hc : Clique edge (!q) N := across h hn' hu (fun x hx => hur x (hn hx))
    (fun _ hx => (mem_filter.mp hx).2)
  have hd : Clique edge (!(!q)) N := by
    apply across h hn' hv (fun x hx => hvr x (hn hx))
    intro x hx
    apply flip
    intro e
    exact hur x (hn hx) (h.triangle u hu v hv x (hn' hx) huv
      (fun e => hur x (hn hx) (congrArg row e)) (fun e => hvr x (hn hx) (congrArg row e))
      (mem_filter.mp hx).2.symm e.symm).2
  have hcM : Clique edge (!(!q)) M := across h hm' hu (fun x hx => hur x (hm hx))
    (fun _ hx => flip (mem_filter.mp hx).2)
  have h1 := incompatible hc hd
  have h3 := clique_bound h hm' hcM
  have hsum : N.card + M.card = A.card :=
    card_filter_add_card_filter_not (s := A) fun x => edge u x = q
  omega

/-- For a single outside vertex, equality in both neighbourhood bounds
would produce disjoint opposite-colour triangles in the row. -/
private theorem single_bound (h : Conditions V row edge) {A : Finset α} {u : α} {r : ρ}
    (hA : A ⊆ V) (hu : u ∈ V) (hur : row u ≠ r) (hr : ∀ x ∈ A, row x = r) :
    A.card ≤ 5 := by
  let N := A.filter fun x => edge u x = true
  let M := A.filter fun x => ¬edge u x = true
  have hn : N ⊆ A := filter_subset _ _
  have hm : M ⊆ A := filter_subset _ _
  have hn' := Subset.trans hn hA
  have hm' := Subset.trans hm hA
  have hc : Clique edge false N := across (q := true) h hn' hu
    (fun x hx e => hur (e.trans (hr x (hn hx)))) (fun _ hx => (mem_filter.mp hx).2)
  have hd : Clique edge true M := across (q := false) h hm' hu
    (fun x hx e => hur (e.trans (hr x (hm hx)))) (fun _ hx => flip (mem_filter.mp hx).2)
  have h1 := clique_bound h hn' hc
  have h2 := clique_bound h hm' hd
  have hsum : N.card + M.card = A.card :=
    card_filter_add_card_filter_not (s := A) fun x => edge u x = true
  by_contra! ha
  exact h.noPair N hn' M hm' r (fun x hx => hr x (hn hx)) (fun x hx => hr x (hm hx))
    (by omega) (by omega) (disjoint_filter_filter_not _ _ _) false hc hd

/-- Seven or more selected vertices occupy one row. No hypothesis about
unselected vertices, the row sizes, or the source of the two colours is needed. -/
theorem seven_starts_one_row (h : Conditions V row edge) (hV : 7 ≤ V.card) :
    ∃ r, ∀ x ∈ V, row x = r := by
  classical
  obtain ⟨T, hT, q, ht, hc⟩ := large_clique h (by omega)
  obtain ⟨r, hr⟩ := clique_row h hT hc ht
  let A := V.filter fun x => row x = r
  let B := V.filter fun x => ¬row x = r
  have hA : A ⊆ V := filter_subset _ _
  have hB : B ⊆ V := filter_subset _ _
  have ar : ∀ x ∈ A, row x = r := fun _ hx => (mem_filter.mp hx).2
  have br : ∀ u ∈ B, row u ≠ r := fun _ hu => (mem_filter.mp hu).2
  have cut : ∀ u ∈ B, ∀ x ∈ A, row u ≠ row x := fun u hu x hx e =>
    br u hu (e.trans (ar x hx))
  have hsum : A.card + B.card = V.card :=
    card_filter_add_card_filter_not (s := V) fun x => row x = r
  refine ⟨r, ?_⟩
  intro u hu
  by_contra hne
  have bound := single_bound h hA hu hne ar
  obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp (show 1 < B.card by omega)
  have bound' := pair_bound h hA (hB hv) (hB hw) hvw (cut v hv) (cut w hw)
  have cb := outside_clique h hT hB
    (fun v hv x hx e => br v hv (e.trans (hr x hx))) hc ht
  have ca := outside_clique h hB hA (fun x hx v hv => Ne.symm (cut v hv x hx))
    cb (by omega)
  have := clique_bound h hB cb
  have := clique_bound h hA ca
  omega

/-- The graph hypotheses permit two rows of three vertices, colouring
within-row edges red and cross-row edges blue. Thus six does not suffice. -/
theorem six_starts_two_rows :
    let V := (univ : Finset (Bool × Fin 3))
    Conditions V Prod.fst (fun x y => x.1 == y.1) ∧ V.card = 6 ∧
      ¬∃ r, ∀ x ∈ V, x.1 = r := by
  have red {A : Finset (Bool × Fin 3)} {r : Bool} (hr : ∀ x ∈ A, x.1 = r)
      {q : Bool} (hc : Clique (fun x y => x.1 == y.1) q A) (hs : A.card = 3) : q = true := by
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < A.card by omega)
    simpa [hr x hx, hr y hy] using (hc x hx y hy hne).symm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp, ?_⟩
  · intro x _ y _
    simp [eq_comm]
  · rintro ⟨a, x⟩ _ ⟨b, y⟩ _ ⟨c, z⟩ _ _ _ _
    cases a <;> cases b <;> cases c <;> simp
  · intro A _ r hr q _
    have he : Set.InjOn Prod.snd (A : Set (Bool × Fin 3)) :=
      fun x hx y hy hxy => Prod.ext ((hr x hx).trans (hr y hy).symm) hxy
    rw [← card_image_of_injOn he]
    simpa using card_le_univ (A.image Prod.snd)
  · intro A _ B _ r hr hs ha hb _ q hc hd
    have ht := red hr hc ha
    have hu := red hs hd hb
    simp [ht] at hu
  · rintro ⟨r, hr⟩
    exact Bool.false_ne_true ((hr (false, 0) (mem_univ _)).trans (hr (true, 0) (mem_univ _)).symm)

end ClassicalSchur.SevenStarts
