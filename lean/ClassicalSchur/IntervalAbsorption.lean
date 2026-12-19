/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Basic

/-!
# Interval absorption: forced deletions and bipartite matching

Let `A` be a sumfree set of naturals below `L`, and let `T = [L, U]` with
`L ≤ U < 2L`. To make `(A \ D) ∪ T` sumfree, the deleted set `D` must contain
the forced set

  `F = {a ∈ A : a ≤ U − L ∨ L ≤ 2a ≤ U}`

(`absorptionForced`), and `D \ F` must be a vertex cover of the graph `G` on
`A \ F` with an edge `ab` (`a ≠ b`) when `L ≤ a + b ≤ U`
(`absorptionGraph`). Both directions hold:
`forced_subset_of_sumFree`, `isVertexCover_of_sumFree` and
`sumFree_of_isVertexCover`. The graph is bipartite, with parts
`A₋ = {a : 2a < L}` and `A₊ = {a : 2a > U}`
(`absorptionGraph_isBipartiteWith`). By König's theorem
(`exists_matching_and_cover`, proved from Hall's theorem), the least number
of deletions is `|F| + ν(G)`, where `ν(G)` is the matching number
(`absorptionCost_eq`), and deleting `F` and a minimum vertex cover attains it
(`exists_absorption_optimal`).

Source: the general theorems research note of 2026-10-04, §1.

Theory completions (claim T-19 of the catalogue of the S(6) results record
of 2026-10-06): `setAbsorptionForced`, `setAbsorptionGraph` and
`setAbsorptionCost` are the forced set, the residual graph and the least
number of deletions for a finite set `T` in place of `[L, U]`; for an
interval they are the interval forms (`setAbsorptionForced_Icc`,
`setAbsorptionGraph_Icc`, `setAbsorptionCost_Icc`). For `A = {4, 7, 9}` and
the sumfree set `T = {11, 13, 16}` the least number of deletions is `2`, not
`|F| + ν(G) = 1` (`setAbsorption_counterexample`): formula (1) needs the
interval hypothesis.
-/

namespace ClassicalSchur

open Finset

/-! ### König's theorem for a finite bipartite relation -/

section Konig

variable {α β : Type*}

/-- König's theorem for a finite bipartite relation `R` between `X` and `Y`:
there are a matching `P` (a set of related pairs, injective on both sides) and
a vertex cover `CX ∪ CY` (every related pair has its left point in `CX` or its
right point in `CY`) with `|CX| + |CY| ≤ |P|`. The proof applies Hall's
theorem after adding `δ` new right vertices joined to all of `X`, where `δ` is
the largest deficiency `|S| − |N(S)|` over `S ⊆ X`. -/
theorem exists_matching_and_cover (X : Finset α) (Y : Finset β) (R : α → β → Prop) :
    ∃ P : Finset (α × β), (∀ p ∈ P, p.1 ∈ X ∧ p.2 ∈ Y ∧ R p.1 p.2) ∧
      (∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) ∧ (∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) ∧
      ∃ CX ⊆ X, ∃ CY ⊆ Y, (∀ x ∈ X, ∀ y ∈ Y, R x y → x ∈ CX ∨ y ∈ CY) ∧
        CX.card + CY.card ≤ P.card := by
  classical
  -- The neighbourhood of a set `s` in `Y`, and the deficiency of `s`.
  let N : Finset α → Finset β := fun s => Y.filter fun y => ∃ x ∈ s, R x y
  let g : Finset α → ℤ := fun s => (s.card : ℤ) - (N s).card
  obtain ⟨s₀, hs₀, hmax⟩ := X.powerset.exists_max_image g ⟨∅, empty_mem_powerset X⟩
  rw [mem_powerset] at hs₀
  have hg0 : 0 ≤ g s₀ := by
    have := hmax ∅ (empty_mem_powerset X)
    simpa [g, N] using this
  set δ := (g s₀).toNat with hδdef
  have hδ : (δ : ℤ) = g s₀ := Int.toNat_of_nonneg hg0
  -- Hall's condition with `δ` new right vertices.
  let t : X → Finset (β ⊕ Fin δ) := fun x => (Y.filter (R x.1)).disjSum univ
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    set s' : Finset α := s.map (Function.Embedding.subtype _) with hs'
    have hsub : (N s').disjSum (univ : Finset (Fin δ)) ⊆ s.biUnion t := by
      rintro (y | i) h
      · rw [inl_mem_disjSum] at h
        obtain ⟨hyY, x, hx, hxy⟩ := mem_filter.mp h
        obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
        exact mem_biUnion.mpr ⟨x', hx', inl_mem_disjSum.mpr (mem_filter.mpr ⟨hyY, hxy⟩)⟩
      · exact mem_biUnion.mpr ⟨x₀, hx₀, inr_mem_disjSum.mpr (mem_univ i)⟩
    have hle := card_le_card hsub
    rw [card_disjSum, card_univ, Fintype.card_fin] at hle
    have hgs := hmax s' (mem_powerset.mpr (by
      intro x hx
      obtain ⟨x', -, rfl⟩ := mem_map.mp hx
      exact x'.2))
    have hcard : s'.card = s.card := card_map _
    have hδ' := hδ
    simp only [g] at hgs hδ'
    omega
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  -- The matching: the pairs `(x, y)` with `f x = inl y`.
  let P : Finset (α × β) :=
    (X ×ˢ Y).filter fun p => ∃ h : p.1 ∈ X, f ⟨p.1, h⟩ = Sum.inl p.2
  have hPmem : ∀ p ∈ P, ∃ h : p.1 ∈ X, f ⟨p.1, h⟩ = Sum.inl p.2 := fun p hp =>
    (mem_filter.mp hp).2
  refine ⟨P, ?_, ?_, ?_, X \ s₀, sdiff_subset, N s₀, filter_subset _ _, ?_, ?_⟩
  · intro p hp
    obtain ⟨hx, hfx⟩ := hPmem p hp
    have := hft ⟨p.1, hx⟩
    rw [hfx, inl_mem_disjSum, mem_filter] at this
    exact ⟨hx, this.1, this.2⟩
  · intro p hp q hq h
    obtain ⟨hx, hfx⟩ := hPmem p hp
    obtain ⟨hx', hfx'⟩ := hPmem q hq
    have e : f ⟨p.1, hx⟩ = f ⟨q.1, hx'⟩ := by simp only [h]
    rw [hfx, hfx', Sum.inl.injEq] at e
    exact Prod.ext h e
  · intro p hp q hq h
    obtain ⟨hx, hfx⟩ := hPmem p hp
    obtain ⟨hx', hfx'⟩ := hPmem q hq
    have e := hfinj (hfx.trans (h ▸ hfx'.symm))
    exact Prod.ext (congrArg Subtype.val e) h
  · intro x hx y hy hxy
    by_cases hxs : x ∈ s₀
    · exact Or.inr (mem_filter.mpr ⟨hy, x, hxs, hxy⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨hx, hxs⟩)
  · -- `|X| ≤ |P| + δ`: the points sent to the new vertices number at most `δ`.
    let XL := X.attach.filter fun x => (f x).isLeft
    let XR := X.attach.filter fun x => ¬ (f x).isLeft
    have hsplit : XL.card + XR.card = X.card := by
      rw [card_filter_add_card_filter_not, card_attach]
    have hXR : XR.card ≤ δ := by
      have := card_le_card_of_injOn f (s := XR)
        (t := (univ : Finset (Fin δ)).map Function.Embedding.inr)
        (fun x hx => by
          have hx' := (mem_filter.mp hx).2
          rcases hfx : f x with y | i
          · rw [hfx] at hx'; simp at hx'
          · exact mem_map.mpr ⟨i, mem_univ _, rfl⟩)
        (fun x _ y _ h => hfinj h)
      simpa using this
    have hXL : XL.card ≤ P.card := by
      have hsub : XL.map (Function.Embedding.subtype _) ⊆ P.image Prod.fst := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
        have hx' := (mem_filter.mp hx).2
        rcases hfx : f x with y | i
        · have hy := hft x
          rw [hfx, inl_mem_disjSum, mem_filter] at hy
          exact mem_image.mpr ⟨(x.1, y),
            mem_filter.mpr ⟨mem_product.mpr ⟨x.2, hy.1⟩, x.2, hfx⟩, rfl⟩
        · rw [hfx] at hx'; simp at hx'
      have := card_le_card hsub
      rw [card_map] at this
      exact this.trans card_image_le
    have hcX : (X \ s₀).card = X.card - s₀.card := card_sdiff_of_subset hs₀
    have hs₀X : s₀.card ≤ X.card := card_le_card hs₀
    simp only [g] at hδ
    omega

end Konig

/-! ### Matchings and vertex covers -/

section Matching

variable {V : Type*}

/-- The matching number `ν(G)`: the largest number of edges of a matching
(Mathlib's `Subgraph.IsMatching`). It is `0` when the edge numbers are not
bounded; for a graph with a finite vertex cover they are bounded
(`ncard_edgeSet_le_card_of_isVertexCover`). -/
noncomputable def matchingNumber (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}

/-- Two edges of a matching that share a vertex are the same edge. -/
theorem eq_of_mem_edgeSet_of_isMatching {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {e e' : Sym2 V} (he : e ∈ M.edgeSet)
    (he' : e' ∈ M.edgeSet) {v : V} (hv : v ∈ e) (hv' : v ∈ e') : e = e' := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
  obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.mp hv'
  rw [SimpleGraph.Subgraph.mem_edgeSet] at he he'
  rw [hM.eq_of_adj_left he he']

/-- A matching has at most as many edges as a finite vertex cover: each edge
has an endpoint in the cover, and two edges of a matching share no
endpoint. -/
theorem ncard_edgeSet_le_card_of_isVertexCover {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {C : Finset V} (hC : G.IsVertexCover (C : Set V)) :
    M.edgeSet.ncard ≤ C.card := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Set.eq_empty_of_isEmpty M.edgeSet]
  have key : ∀ e ∈ M.edgeSet, ∃ v ∈ e, v ∈ C := by
    intro e he
    induction e using Sym2.ind with
    | mk v w =>
      rcases hC (M.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp he)) with h | h
      · exact ⟨v, Sym2.mem_mk_left v w, h⟩
      · exact ⟨w, Sym2.mem_mk_right v w, h⟩
  choose! f hfe hfC using key
  rw [← Set.ncard_coe_finset C]
  refine Set.ncard_le_ncard_of_injOn f (fun e he => hfC e he) ?_ (C.finite_toSet)
  intro e he e' he' h
  exact eq_of_mem_edgeSet_of_isMatching hM he he' (hfe e he) (h ▸ hfe e' he')

/-- The empty subgraph is a matching. -/
theorem isMatching_bot (G : SimpleGraph V) : (⊥ : G.Subgraph).IsMatching := by
  intro v hv
  exact absurd hv (by simp)

/-- With a finite vertex cover `C`, every matching has at most `ν(G)` edges. -/
theorem ncard_edgeSet_le_matchingNumber {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ matchingNumber G :=
  le_csSup ⟨C.card, by rintro _ ⟨M', hM', rfl⟩; exact ncard_edgeSet_le_card_of_isVertexCover hM' hC⟩
    ⟨M, hM, rfl⟩

/-- `ν(G)` is at most the size of any finite vertex cover. -/
theorem matchingNumber_le_card_of_isVertexCover {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) : matchingNumber G ≤ C.card :=
  csSup_le ⟨0, ⊥, isMatching_bot G, by simp⟩
    (by rintro _ ⟨M, hM, rfl⟩; exact ncard_edgeSet_le_card_of_isVertexCover hM hC)

/-- The subgraph of the edges `p.1 p.2`, `p ∈ P`. -/
private def pairSubgraph (G : SimpleGraph V) (P : Finset (V × V))
    (hP : ∀ p ∈ P, G.Adj p.1 p.2) : G.Subgraph where
  verts := {v | ∃ p ∈ P, v = p.1 ∨ v = p.2}
  Adj v w := (v, w) ∈ P ∨ (w, v) ∈ P
  adj_sub := by
    rintro v w (h | h)
    · exact hP _ h
    · exact (hP _ h).symm
  edge_vert := by
    rintro v w (h | h)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  symm := ⟨fun _ _ h => h.symm⟩

/-- A set of edges between two disjoint sets that is injective on both sides
spans a matching with `|P|` edges. -/
private theorem pairSubgraph_spec (G : SimpleGraph V) (P : Finset (V × V))
    (hP : ∀ p ∈ P, G.Adj p.1 p.2) {X Y : Set V} (hXY : Disjoint X Y)
    (hX : ∀ p ∈ P, p.1 ∈ X) (hY : ∀ p ∈ P, p.2 ∈ Y)
    (h1 : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) (h2 : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) :
    (pairSubgraph G P hP).IsMatching ∧ (pairSubgraph G P hP).edgeSet.ncard = P.card := by
  have hne : ∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.2 := fun p hp q hq h =>
    Set.disjoint_left.mp hXY (hX p hp) (h ▸ hY q hq)
  constructor
  · rintro v ⟨p, hp, rfl | rfl⟩
    · refine ⟨p.2, Or.inl hp, ?_⟩
      rintro w (h | h)
      · exact congrArg Prod.snd (h1 _ h _ hp rfl)
      · exact absurd rfl (hne p hp _ h)
    · refine ⟨p.1, Or.inr hp, ?_⟩
      rintro w (h | h)
      · exact absurd rfl (hne _ h p hp)
      · exact congrArg Prod.fst (h2 _ h _ hp rfl)
  · have hset : (pairSubgraph G P hP).edgeSet = (fun p : V × V => s(p.1, p.2)) '' (P : Set _) := by
      ext e
      induction e using Sym2.ind with
      | mk v w =>
        rw [SimpleGraph.Subgraph.mem_edgeSet]
        constructor
        · rintro (h | h)
          · exact ⟨(v, w), h, rfl⟩
          · exact ⟨(w, v), h, Sym2.eq_swap⟩
        · rintro ⟨p, hp, he⟩
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl hp
          · exact Or.inr hp
    rw [hset, Set.InjOn.ncard_image, Set.ncard_coe_finset]
    intro p hp q hq he
    rcases Sym2.eq_iff.mp he with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact h1 p hp q hq e1
    · exact absurd e1 (hne p hp q hq)

/-- A set of edges between two disjoint sets that is injective on both sides
gives a lower bound on the matching number, when `G` has a finite vertex
cover. -/
theorem card_le_matchingNumber {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsVertexCover (C : Set V)) (P : Finset (V × V)) (hP : ∀ p ∈ P, G.Adj p.1 p.2)
    {X Y : Set V} (hXY : Disjoint X Y) (hX : ∀ p ∈ P, p.1 ∈ X) (hY : ∀ p ∈ P, p.2 ∈ Y)
    (h1 : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) (h2 : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) :
    P.card ≤ matchingNumber G := by
  obtain ⟨hM, hcard⟩ := pairSubgraph_spec G P hP hXY hX hY h1 h2
  exact hcard ▸ ncard_edgeSet_le_matchingNumber hC hM

end Matching

/-! ### Interval absorption -/

/-- The forced set `F = {a ∈ A : a ≤ U − L ∨ L ≤ 2a ≤ U}`: the points of `A`
that are a difference of two points of `[L, U]`, or half of a point of
`[L, U]`. -/
def absorptionForced (A : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  A.filter fun a => a ≤ U - L ∨ (L ≤ 2 * a ∧ 2 * a ≤ U)

/-- The residual graph `G` on `A \ F`: an edge between distinct `a, b` when
`L ≤ a + b ≤ U`. The other naturals are isolated vertices. -/
def absorptionGraph (A : Finset ℕ) (L U : ℕ) : SimpleGraph ℕ where
  Adj a b := a ≠ b ∧ a ∈ A \ absorptionForced A L U ∧ b ∈ A \ absorptionForced A L U ∧
    L ≤ a + b ∧ a + b ≤ U
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, by omega, by omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in the residual graph. -/
@[simp]
theorem absorptionGraph_adj {A : Finset ℕ} {L U a b : ℕ} :
    (absorptionGraph A L U).Adj a b ↔ a ≠ b ∧ a ∈ A \ absorptionForced A L U ∧
      b ∈ A \ absorptionForced A L U ∧ L ≤ a + b ∧ a + b ≤ U :=
  Iff.rfl

/-- The lower part `A₋ = {a ∈ A \ F : 2a < L}`. -/
def absorptionLower (A : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  (A \ absorptionForced A L U).filter fun a => 2 * a < L

/-- The upper part `A₊ = {a ∈ A \ F : 2a > U}`. -/
def absorptionUpper (A : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  (A \ absorptionForced A L U).filter fun a => U < 2 * a

/-- The least number of points of `A` to delete so that the rest of `A`
together with `[L, U]` is sumfree. -/
noncomputable def absorptionCost (A : Finset ℕ) (L U : ℕ) : ℕ :=
  sInf {k | ∃ D ⊆ A, SumFree (((A \ D : Finset ℕ) : Set ℕ) ∪ Set.Icc L U) ∧ D.card = k}

variable {A : Finset ℕ} {L U : ℕ}

/-- A point of `A \ F` has `2a < L` or `2a > U`. -/
theorem lt_or_lt_of_mem_sdiff_absorptionForced {a : ℕ} (ha : a ∈ A \ absorptionForced A L U) :
    2 * a < L ∨ U < 2 * a := by
  rw [mem_sdiff, absorptionForced, mem_filter] at ha
  obtain ⟨haA, haF⟩ := ha
  by_contra hcon
  exact haF ⟨haA, Or.inr ⟨by omega, by omega⟩⟩

/-- Every point of `A \ F` lies in `A₋` or in `A₊`. -/
theorem absorptionLower_union_absorptionUpper :
    absorptionLower A L U ∪ absorptionUpper A L U = A \ absorptionForced A L U := by
  ext a
  simp only [absorptionLower, absorptionUpper, mem_union, mem_filter]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro h
    rcases lt_or_lt_of_mem_sdiff_absorptionForced h with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

/-- The residual graph is bipartite with parts `A₋` and `A₊`: two points
with `2a < L` sum to less than `L`, and two points with `2a > U` sum to more
than `U`. -/
theorem absorptionGraph_isBipartiteWith (hLU : L ≤ U) :
    (absorptionGraph A L U).IsBipartiteWith (absorptionLower A L U : Set ℕ)
      (absorptionUpper A L U : Set ℕ) where
  disjoint := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro a ha ha'
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp ha').2
    omega
  mem_of_adj := by
    intro a b hab
    obtain ⟨-, ha, hb, h1, h2⟩ := absorptionGraph_adj.mp hab
    simp only [absorptionLower, absorptionUpper, coe_filter, Set.mem_ofPred_eq]
    rcases lt_or_lt_of_mem_sdiff_absorptionForced ha with ha' | ha' <;>
      rcases lt_or_lt_of_mem_sdiff_absorptionForced hb with hb' | hb'
    · omega
    · exact Or.inl ⟨⟨ha, ha'⟩, hb, hb'⟩
    · exact Or.inr ⟨⟨ha, ha'⟩, hb, hb'⟩
    · omega

/-- A sumfree set of naturals does not contain `0`. -/
theorem pos_of_mem_of_sumFree {S : Set ℕ} (hS : SumFree S) {a : ℕ} (ha : a ∈ S) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with rfl | h
  · exact absurd ha (hS 0 ha 0 ha)
  · exact h

/-- (⇒), first part: if `(A \ D) ∪ [L, U]` is sumfree, then `D` contains the
forced set. -/
theorem forced_subset_of_sumFree (hA : SumFree (A : Set ℕ)) {D : Finset ℕ}
    (h : SumFree (((A \ D : Finset ℕ) : Set ℕ) ∪ Set.Icc L U)) :
    absorptionForced A L U ⊆ D := by
  intro a ha
  rw [absorptionForced, mem_filter] at ha
  obtain ⟨haA, hcase⟩ := ha
  by_contra haD
  have haS : a ∈ ((A \ D : Finset ℕ) : Set ℕ) ∪ Set.Icc L U :=
    Or.inl (by simp [haA, haD])
  rcases hcase with h1 | ⟨h2, h3⟩
  · have := pos_of_mem_of_sumFree hA (Finset.mem_coe.mpr haA)
    exact h a haS L (Or.inr ⟨le_rfl, by omega⟩) (Or.inr ⟨by omega, by omega⟩)
  · exact h a haS a haS (Or.inr ⟨by omega, by omega⟩)

/-- (⇒), second part: if `(A \ D) ∪ [L, U]` is sumfree, then `D \ F` is a
vertex cover of the residual graph. -/
theorem isVertexCover_of_sumFree {D : Finset ℕ}
    (h : SumFree (((A \ D : Finset ℕ) : Set ℕ) ∪ Set.Icc L U)) :
    (absorptionGraph A L U).IsVertexCover ((D \ absorptionForced A L U : Finset ℕ) : Set ℕ) := by
  intro a b hab
  obtain ⟨-, ha, hb, h1, h2⟩ := absorptionGraph_adj.mp hab
  rw [mem_sdiff] at ha hb
  by_contra hc
  simp only [coe_sdiff, Set.mem_sdiff, Finset.mem_coe, not_or, not_and, not_not] at hc
  have haD : a ∉ D := fun haD => ha.2 (hc.1 haD)
  have hbD : b ∉ D := fun hbD => hb.2 (hc.2 hbD)
  exact h a (Or.inl (by simp [ha.1, haD])) b (Or.inl (by simp [hb.1, hbD]))
    (Or.inr ⟨h1, h2⟩)

/-- (⇐): if `D` contains the forced set and `D \ F` is a vertex cover of the
residual graph, then `(A \ D) ∪ [L, U]` is sumfree. -/
theorem sumFree_of_isVertexCover (hA : SumFree (A : Set ℕ)) (hAL : ∀ a ∈ A, a < L)
    (hU : U < 2 * L) {D : Finset ℕ} (hF : absorptionForced A L U ⊆ D)
    (hC : (absorptionGraph A L U).IsVertexCover ((D \ absorptionForced A L U : Finset ℕ) : Set ℕ)) :
    SumFree (((A \ D : Finset ℕ) : Set ℕ) ∪ Set.Icc L U) := by
  have hforced : ∀ x ∈ A, (x ≤ U - L ∨ (L ≤ 2 * x ∧ 2 * x ≤ U)) → x ∈ D := fun x hx h =>
    hF (mem_filter.mpr ⟨hx, h⟩)
  have hres : ∀ x ∈ A, x ∉ D → x ∈ A \ absorptionForced A L U := fun x hx hxD =>
    mem_sdiff.mpr ⟨hx, fun hxF => hxD (hF hxF)⟩
  intro x hx y hy hxy
  simp only [Set.mem_union, Finset.mem_coe, mem_sdiff, Set.mem_Icc] at hx hy hxy
  rcases hx with ⟨hxA, hxD⟩ | ⟨hx1, hx2⟩ <;> rcases hy with ⟨hyA, hyD⟩ | ⟨hy1, hy2⟩
  · rcases hxy with ⟨hxyA, -⟩ | ⟨h1, h2⟩
    · exact hA x hxA y hyA hxyA
    · by_cases hxy' : x = y
      · subst hxy'
        exact hxD (hforced x hxA (Or.inr ⟨by omega, by omega⟩))
      · rcases hC (absorptionGraph_adj.mpr ⟨hxy', hres x hxA hxD, hres y hyA hyD, h1, h2⟩)
          with h | h
        · exact hxD (mem_sdiff.mp h).1
        · exact hyD (mem_sdiff.mp h).1
  · rcases hxy with ⟨hxyA, -⟩ | ⟨-, h2⟩
    · have := hAL _ hxyA
      omega
    · exact hxD (hforced x hxA (Or.inl (by omega)))
  · rcases hxy with ⟨hxyA, -⟩ | ⟨-, h2⟩
    · have := hAL _ hxyA
      omega
    · exact hyD (hforced y hyA (Or.inl (by omega)))
  · rcases hxy with ⟨hxyA, -⟩ | ⟨h1, h2⟩
    · have := hAL _ hxyA
      omega
    · omega

/-- Both directions of the characterization, as one statement. -/
theorem sumFree_union_Icc_iff (hA : SumFree (A : Set ℕ)) (hAL : ∀ a ∈ A, a < L)
    (hU : U < 2 * L) (D : Finset ℕ) :
    SumFree (((A \ D : Finset ℕ) : Set ℕ) ∪ Set.Icc L U) ↔
      absorptionForced A L U ⊆ D ∧
        (absorptionGraph A L U).IsVertexCover ((D \ absorptionForced A L U : Finset ℕ) : Set ℕ) :=
  ⟨fun h => ⟨forced_subset_of_sumFree hA h, isVertexCover_of_sumFree h⟩,
    fun h => sumFree_of_isVertexCover hA hAL hU h.1 h.2⟩

/-- `A \ F` is a vertex cover of the residual graph. -/
theorem isVertexCover_sdiff_absorptionForced :
    (absorptionGraph A L U).IsVertexCover ((A \ absorptionForced A L U : Finset ℕ) : Set ℕ) :=
  fun _ _ h => Or.inl (Finset.mem_coe.mpr h.2.1)

/-- König's theorem for the residual graph: it has a vertex cover
`C ⊆ A \ F` with `|C| = ν(G)`. -/
theorem exists_isVertexCover_card_eq_matchingNumber (hLU : L ≤ U) :
    ∃ C ⊆ A \ absorptionForced A L U, (absorptionGraph A L U).IsVertexCover (C : Set ℕ) ∧
      C.card = matchingNumber (absorptionGraph A L U) := by
  classical
  set G := absorptionGraph A L U
  have hbip := absorptionGraph_isBipartiteWith (A := A) hLU
  obtain ⟨P, hP, h1, h2, CX, hCX, CY, hCY, hcov, hcard⟩ :=
    exists_matching_and_cover (absorptionLower A L U) (absorptionUpper A L U)
      (fun x y => L ≤ x + y ∧ x + y ≤ U)
  have hlow : absorptionLower A L U ⊆ A \ absorptionForced A L U := filter_subset _ _
  have hupp : absorptionUpper A L U ⊆ A \ absorptionForced A L U := filter_subset _ _
  have hC : G.IsVertexCover ((CX ∪ CY : Finset ℕ) : Set ℕ) := by
    intro a b hab
    simp only [coe_union, Set.mem_union, Finset.mem_coe]
    rcases hbip.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hcov a ha b hb ⟨hab.2.2.2.1, hab.2.2.2.2⟩ with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases hcov b hb a ha ⟨by have := hab.2.2.2.1; omega, by have := hab.2.2.2.2; omega⟩
        with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
  have hle : P.card ≤ matchingNumber G := by
    refine card_le_matchingNumber isVertexCover_sdiff_absorptionForced P ?_ hbip.disjoint
      (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.1) h1 h2
    intro p hp
    obtain ⟨hp1, hp2, hs1, hs2⟩ := hP p hp
    refine absorptionGraph_adj.mpr ⟨?_, hlow hp1, hupp hp2, hs1, hs2⟩
    intro h
    exact Set.disjoint_left.mp hbip.disjoint (Finset.mem_coe.mpr hp1)
      (Finset.mem_coe.mpr (h ▸ hp2))
  refine ⟨CX ∪ CY, union_subset (hCX.trans hlow) (hCY.trans hupp), hC, le_antisymm ?_ ?_⟩
  · exact (card_union_le _ _).trans (hcard.trans hle)
  · exact matchingNumber_le_card_of_isVertexCover hC

/-- Deleting the forced set and a vertex cover of the residual graph leaves a
sumfree set together with `[L, U]`. -/
theorem sumFree_forced_union_cover (hA : SumFree (A : Set ℕ)) (hAL : ∀ a ∈ A, a < L)
    (hU : U < 2 * L) {C : Finset ℕ} (hC : (absorptionGraph A L U).IsVertexCover (C : Set ℕ)) :
    SumFree (((A \ (absorptionForced A L U ∪ C) : Finset ℕ) : Set ℕ) ∪ Set.Icc L U) := by
  refine sumFree_of_isVertexCover hA hAL hU subset_union_left ?_
  intro a b hab
  have ha := (mem_sdiff.mp hab.2.1).2
  have hb := (mem_sdiff.mp hab.2.2.1).2
  rcases hC hab with h | h
  · exact Or.inl (by simp only [coe_sdiff, coe_union, Set.mem_sdiff, Set.mem_union,
      Finset.mem_coe] at h ⊢; exact ⟨Or.inr h, ha⟩)
  · exact Or.inr (by simp only [coe_sdiff, coe_union, Set.mem_sdiff, Set.mem_union,
      Finset.mem_coe] at h ⊢; exact ⟨Or.inr h, hb⟩)

/-- The lower bound of (1): if `(A \ D) ∪ [L, U]` is sumfree, then
`|F| + ν(G) ≤ |D|`. -/
theorem card_forced_add_matchingNumber_le (hA : SumFree (A : Set ℕ)) {D : Finset ℕ}
    (hD : SumFree (((A \ D : Finset ℕ) : Set ℕ) ∪ Set.Icc L U)) :
    (absorptionForced A L U).card + matchingNumber (absorptionGraph A L U) ≤ D.card := by
  have hF := forced_subset_of_sumFree hA hD
  have h1 := matchingNumber_le_card_of_isVertexCover (isVertexCover_of_sumFree hD)
  have h2 : (D \ absorptionForced A L U).card = D.card - (absorptionForced A L U).card :=
    card_sdiff_of_subset hF
  have h3 := card_le_card hF
  omega

/-- Equation (1) when the interval `[L, U]` is nonempty. -/
private theorem absorptionCost_eq_of_le (hA : SumFree (A : Set ℕ)) (hAL : ∀ a ∈ A, a < L)
    (hLU : L ≤ U) (hU : U < 2 * L) :
    absorptionCost A L U =
      (absorptionForced A L U).card + matchingNumber (absorptionGraph A L U) := by
  obtain ⟨C, hCsub, hC, hCcard⟩ := exists_isVertexCover_card_eq_matchingNumber (A := A) hLU
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨absorptionForced A L U ∪ C,
      union_subset (filter_subset _ _) (hCsub.trans sdiff_subset),
      sumFree_forced_union_cover hA hAL hU hC, ?_⟩
    rw [card_union_of_disjoint (Disjoint.mono_right hCsub disjoint_sdiff), hCcard]
  · apply le_csInf
    · exact ⟨_, A, Subset.refl A, sumFree_of_isVertexCover hA hAL hU (filter_subset _ _)
        isVertexCover_sdiff_absorptionForced, rfl⟩
    · rintro _ ⟨D, -, hD, rfl⟩
      exact card_forced_add_matchingNumber_le hA hD


/-- Interval absorption, equation (1) of the note: the least number of
deletions from `A` that make `(A \ D) ∪ [L, U]` sumfree is `|F| + ν(G)`.
When `U < L` both sides are `0`. -/
theorem absorptionCost_eq (hA : SumFree (A : Set ℕ)) (hAL : ∀ a ∈ A, a < L)
    (hU : U < 2 * L) :
    absorptionCost A L U =
      (absorptionForced A L U).card + matchingNumber (absorptionGraph A L U) := by
  by_cases hLU : L ≤ U
  · exact absorptionCost_eq_of_le hA hAL hLU hU
  have hc : absorptionCost A L U = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    rw [Finset.sdiff_empty, Set.Icc_eq_empty hLU, Set.union_empty]
    exact hA
  have hf : absorptionForced A L U = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro a ha h
    have := pos_of_mem_of_sumFree hA (Finset.mem_coe.mpr ha)
    omega
  have hm : matchingNumber (absorptionGraph A L U) = 0 := by
    apply Nat.eq_zero_of_le_zero
    have h := matchingNumber_le_card_of_isVertexCover (G := absorptionGraph A L U)
      (C := ∅) (by
        intro a b hab
        exact absurd (le_trans hab.2.2.2.1 hab.2.2.2.2) hLU)
    simpa using h
  rw [hc, hf, hm, Finset.card_empty]

/-- Attainment in (1): there is a vertex cover `C ⊆ A \ F` of the residual
graph with `|C| = ν(G)`, and deleting `F ∪ C` attains the least number of
deletions. -/
theorem exists_absorption_optimal (hA : SumFree (A : Set ℕ)) (hAL : ∀ a ∈ A, a < L)
    (hLU : L ≤ U) (hU : U < 2 * L) :
    ∃ C ⊆ A \ absorptionForced A L U, (absorptionGraph A L U).IsVertexCover (C : Set ℕ) ∧
      C.card = matchingNumber (absorptionGraph A L U) ∧
      SumFree (((A \ (absorptionForced A L U ∪ C) : Finset ℕ) : Set ℕ) ∪ Set.Icc L U) ∧
      (absorptionForced A L U ∪ C).card = absorptionCost A L U := by
  obtain ⟨C, hCsub, hC, hCcard⟩ := exists_isVertexCover_card_eq_matchingNumber (A := A) hLU
  refine ⟨C, hCsub, hC, hCcard, sumFree_forced_union_cover hA hAL hU hC, ?_⟩
  rw [absorptionCost_eq hA hAL hU, card_union_of_disjoint
    (Disjoint.mono_right hCsub disjoint_sdiff), hCcard]

/-- The lower bound also holds when other points join the colour class of
`A` (review note of §1.6): if a sumfree set `B` contains `[L, U]` and meets
`A` in `A \ D`, then `|F| + ν(G) ≤ |D|`. -/
theorem card_forced_add_matchingNumber_le_of_subset (hA : SumFree (A : Set ℕ)) {D : Finset ℕ}
    {B : Set ℕ} (hB : SumFree B) (hTB : Set.Icc L U ⊆ B)
    (hAB : ((A \ D : Finset ℕ) : Set ℕ) ⊆ B) :
    (absorptionForced A L U).card + matchingNumber (absorptionGraph A L U) ≤ D.card := by
  refine card_forced_add_matchingNumber_le hA fun x hx y hy hxy => ?_
  have hsub := Set.union_subset hAB hTB
  exact hB x (hsub hx) y (hsub hy) (hsub hxy)

/-! ### Set forms and T-19: the interval hypothesis matters -/

/-- The least number of points of `A` to delete so that the rest of `A`
together with the finite set `T` is sumfree. For `T = [L, U]` this is
`absorptionCost A L U`. -/
noncomputable def setAbsorptionCost (A T : Finset ℕ) : ℕ :=
  sInf {k | ∃ D ⊆ A, SumFree (((A \ D : Finset ℕ) : Set ℕ) ∪ (T : Set ℕ)) ∧ D.card = k}

/-- The forced set for a finite set `T`: the points `a ∈ A` with `a + t ∈ T`
for some `t ∈ T` (a difference of two points of `T`) or with `2a ∈ T`. For
`T = [L, U]` and `A` sumfree below `L` this is `absorptionForced A L U`. -/
def setAbsorptionForced (A T : Finset ℕ) : Finset ℕ :=
  A.filter fun a => (∃ t ∈ T, a + t ∈ T) ∨ 2 * a ∈ T

/-- The residual graph for a finite set `T`: an edge between distinct
`a, b ∈ A \ F` when `a + b ∈ T`. -/
def setAbsorptionGraph (A T : Finset ℕ) : SimpleGraph ℕ where
  Adj a b := a ≠ b ∧ a ∈ A \ setAbsorptionForced A T ∧ b ∈ A \ setAbsorptionForced A T ∧
    a + b ∈ T
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, by rw [Nat.add_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For an interval, the forced set of a finite set is the forced set of
interval absorption. -/
theorem setAbsorptionForced_Icc {A : Finset ℕ} {L U : ℕ} (hLU : L ≤ U) :
    setAbsorptionForced A (Icc L U) = absorptionForced A L U := by
  unfold setAbsorptionForced absorptionForced
  refine filter_congr fun a _ => ?_
  simp only [mem_Icc]
  constructor
  · rintro (⟨t, ⟨ht1, ht2⟩, h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h1, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl ⟨L, ⟨le_rfl, hLU⟩, by omega, by omega⟩
    · exact Or.inr ⟨h1, h2⟩

/-- For an interval, the residual graph of a finite set is the residual graph
of interval absorption. -/
theorem setAbsorptionGraph_Icc {A : Finset ℕ} {L U : ℕ} (hLU : L ≤ U) :
    setAbsorptionGraph A (Icc L U) = absorptionGraph A L U := by
  ext a b
  rw [absorptionGraph_adj]
  show _ ∧ _ ∧ _ ∧ _ ↔ _
  rw [setAbsorptionForced_Icc hLU, mem_Icc]

/-- For an interval, the cost for a finite set is `absorptionCost`. -/
theorem setAbsorptionCost_Icc (A : Finset ℕ) (L U : ℕ) :
    setAbsorptionCost A (Icc L U) = absorptionCost A L U := by
  unfold setAbsorptionCost absorptionCost
  rw [coe_Icc]

private theorem setAbsorptionForced_counterexample :
    setAbsorptionForced {4, 7, 9} {11, 13, 16} = ∅ := by
  decide +kernel

private theorem setAbsorption_counterexample_lower :
    ∀ D ∈ ({4, 7, 9} : Finset ℕ).powerset,
      (∀ x ∈ ({4, 7, 9} \ D ∪ {11, 13, 16} : Finset ℕ),
        ∀ y ∈ ({4, 7, 9} \ D ∪ {11, 13, 16} : Finset ℕ),
          x + y ∉ ({4, 7, 9} \ D ∪ {11, 13, 16} : Finset ℕ)) → 2 ≤ D.card := by
  decide +kernel

private theorem setAbsorption_counterexample_upper :
    ∀ x ∈ ({9, 11, 13, 16} : Finset ℕ), ∀ y ∈ ({9, 11, 13, 16} : Finset ℕ),
      x + y ∉ ({9, 11, 13, 16} : Finset ℕ) := by
  decide +kernel

private theorem setAbsorptionGraph_counterexample_adj {a b : ℕ}
    (h : (setAbsorptionGraph {4, 7, 9} {11, 13, 16}).Adj a b) :
    (a = 4 ∨ a = 7 ∨ a = 9) ∧ (b = 4 ∨ b = 7 ∨ b = 9) ∧ a ≠ b := by
  obtain ⟨hab, ha, hb, -⟩ := h
  rw [setAbsorptionForced_counterexample] at ha hb
  simp only [sdiff_empty, mem_insert, mem_singleton] at ha hb
  exact ⟨ha, hb, hab⟩

/-- **T-19.** `A = {4, 7, 9}` and `T = {11, 13, 16}` are sumfree, `T` lies
above `A`, there is no forced deletion, and the residual graph is the
triangle `4, 7, 9` (matching number `1`, every vertex cover has at least two
points); the least number of deletions is `2`, not `|F| + ν(G) = 1`. So
formula (1) of interval absorption fails when the interval `T` is replaced
by a sumfree set. -/
theorem setAbsorption_counterexample :
    SumFree (({4, 7, 9} : Finset ℕ) : Set ℕ) ∧ SumFree (({11, 13, 16} : Finset ℕ) : Set ℕ) ∧
    (∀ a ∈ ({4, 7, 9} : Finset ℕ), ∀ t ∈ ({11, 13, 16} : Finset ℕ), a < t) ∧
    setAbsorptionForced {4, 7, 9} {11, 13, 16} = ∅ ∧
    matchingNumber (setAbsorptionGraph {4, 7, 9} {11, 13, 16}) = 1 ∧
    (∀ C : Finset ℕ, (setAbsorptionGraph {4, 7, 9} {11, 13, 16}).IsVertexCover (C : Set ℕ) →
      2 ≤ C.card) ∧
    setAbsorptionCost {4, 7, 9} {11, 13, 16} = 2 ∧
    setAbsorptionCost {4, 7, 9} {11, 13, 16} ≠
      (setAbsorptionForced {4, 7, 9} {11, 13, 16}).card +
        matchingNumber (setAbsorptionGraph {4, 7, 9} {11, 13, 16}) := by
  set G := setAbsorptionGraph {4, 7, 9} {11, 13, 16} with hG
  have hadj : ∀ a b, (a = 4 ∧ b = 7) ∨ (a = 4 ∧ b = 9) ∨ (a = 7 ∧ b = 9) → G.Adj a b := by
    intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by decide, by rw [setAbsorptionForced_counterexample]; decide,
        by rw [setAbsorptionForced_counterexample]; decide, by decide⟩
  have hcov : G.IsVertexCover ((({4, 7} : Finset ℕ)) : Set ℕ) := by
    intro a b hab
    obtain ⟨ha, hb, hne⟩ := setAbsorptionGraph_counterexample_adj hab
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hnu : matchingNumber G = 1 := by
    apply le_antisymm
    · unfold matchingNumber
      refine csSup_le ⟨0, ⊥, isMatching_bot G, by simp⟩ ?_
      rintro _ ⟨M, hM, rfl⟩
      by_cases hfin : M.edgeSet.Finite
      · rw [Set.ncard_le_one_iff hfin]
        intro e e' he he'
        induction e using Sym2.ind with
        | mk a b =>
        induction e' using Sym2.ind with
        | mk a' b' =>
        have h1 := setAbsorptionGraph_counterexample_adj
          (M.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp he))
        have h2 := setAbsorptionGraph_counterexample_adj
          (M.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp he'))
        have hshare : a = a' ∨ a = b' ∨ b = a' ∨ b = b' := by omega
        rcases hshare with h | h | h | h
        · exact eq_of_mem_edgeSet_of_isMatching hM he he' (Sym2.mem_mk_left a b)
            (h ▸ Sym2.mem_mk_left a' b')
        · exact eq_of_mem_edgeSet_of_isMatching hM he he' (Sym2.mem_mk_left a b)
            (h ▸ Sym2.mem_mk_right a' b')
        · exact eq_of_mem_edgeSet_of_isMatching hM he he' (Sym2.mem_mk_right a b)
            (h ▸ Sym2.mem_mk_left a' b')
        · exact eq_of_mem_edgeSet_of_isMatching hM he he' (Sym2.mem_mk_right a b)
            (h ▸ Sym2.mem_mk_right a' b')
      · rw [Set.Infinite.ncard hfin]
        exact Nat.zero_le 1
    · have := card_le_matchingNumber hcov {(4, 7)} (fun p hp => by
        rw [mem_singleton] at hp
        subst hp
        exact hadj 4 7 (Or.inl ⟨rfl, rfl⟩)) (X := {4}) (Y := {7}) (by simp)
        (by simp) (by simp) (by simp) (by simp)
      simpa using this
  have hcost : setAbsorptionCost {4, 7, 9} {11, 13, 16} = 2 := by
    apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨{4, 7}, by decide, ?_, rfl⟩
      intro x hx y hy hxy
      have e : (((({4, 7, 9} : Finset ℕ) \ {4, 7} : Finset ℕ) : Set ℕ) ∪
          ((({11, 13, 16} : Finset ℕ)) : Set ℕ)) = (({9, 11, 13, 16} : Finset ℕ) : Set ℕ) := by
        rw [← coe_union]
        congr 1
      rw [e, mem_coe] at hx hy hxy
      exact setAbsorption_counterexample_upper x hx y hy hxy
    · unfold setAbsorptionCost
      refine le_csInf ⟨_, {4, 7, 9}, Subset.refl _, ?_, rfl⟩ ?_
      · intro x hx y hy hxy
        simp only [Finset.sdiff_self, coe_empty, Set.empty_union, coe_insert, coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hxy
        omega
      rintro _ ⟨D, hD, hS, rfl⟩
      refine setAbsorption_counterexample_lower D (mem_powerset.mpr hD) fun x hx y hy hxy => ?_
      rw [← coe_union] at hS
      exact hS x (mem_coe.mpr hx) y (mem_coe.mpr hy) (mem_coe.mpr hxy)
  refine ⟨?_, ?_, by decide, setAbsorptionForced_counterexample, hnu, ?_, hcost, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hxy
    omega
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hxy
    omega
  · intro C hC
    have h1 := hC (hadj 4 7 (Or.inl ⟨rfl, rfl⟩))
    have h2 := hC (hadj 4 9 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h3 := hC (hadj 7 9 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    simp only [mem_coe] at h1 h2 h3
    by_contra hlt
    rw [not_le, Nat.lt_succ_iff, Finset.card_le_one] at hlt
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      · have e1 := hlt _ h1 _ h2
        have e2 := hlt _ h1 _ h3
        have e3 := hlt _ h2 _ h3
        omega
  · rw [hcost, setAbsorptionForced_counterexample, hnu]
    decide

/-! ### The example of §1.3 -/

/-- In the example `A = {5, 8, 9, 12}`, `T = [13, 16]`, the forced set is
`{8}` (`8 + 8 = 16`). -/
theorem absorptionForced_example : absorptionForced {5, 8, 9, 12} 13 16 = {8} := by
  decide

/-- In the example, the residual graph on `{5, 9, 12}` has the single edge
`{5, 9}` (`5 + 9 = 14`), so `ν(G) = 1`. -/
theorem matchingNumber_example : matchingNumber (absorptionGraph {5, 8, 9, 12} 13 16) = 1 := by
  have hcov : (absorptionGraph {5, 8, 9, 12} 13 16).IsVertexCover
      ((({5} : Finset ℕ)) : Set ℕ) := by
    intro a b hab
    obtain ⟨-, ha, hb, h1, h2⟩ := absorptionGraph_adj.mp hab
    rw [absorptionForced_example] at ha hb
    simp only [coe_singleton, Set.mem_singleton_iff]
    simp only [mem_sdiff, mem_insert, mem_singleton] at ha hb
    omega
  apply le_antisymm
  · exact matchingNumber_le_card_of_isVertexCover hcov
  · refine card_le_matchingNumber hcov {(5, 9)} ?_ (X := {5}) (Y := {9}) (by simp) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_singleton] at hp
      subst hp
      rw [absorptionGraph_adj, absorptionForced_example]
      decide
    all_goals simp

private theorem sumFree_example_base : SumFree (({5, 8, 9, 12} : Finset ℕ) : Set ℕ) := by
  intro x hx y hy hxy
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hxy
  omega

/-- The least number of deletions in the example of §1.3 is `2`
(`|F| + ν(G) = 1 + 1`). -/
theorem absorptionCost_example : absorptionCost {5, 8, 9, 12} 13 16 = 2 := by
  rw [absorptionCost_eq sumFree_example_base (by decide) (by norm_num),
    absorptionForced_example, matchingNumber_example]
  rfl

/-- In the example, deleting `F ∪ {5} = {5, 8}` attains the minimum:
`{9, 12} ∪ [13, 16]` is sumfree. -/
theorem sumFree_example : SumFree ((({9, 12} : Finset ℕ) : Set ℕ) ∪ Set.Icc 13 16) := by
  have hcov : (absorptionGraph {5, 8, 9, 12} 13 16).IsVertexCover
      ((({5} : Finset ℕ)) : Set ℕ) := by
    intro a b hab
    obtain ⟨-, ha, hb, h1, h2⟩ := absorptionGraph_adj.mp hab
    rw [absorptionForced_example] at ha hb
    simp only [coe_singleton, Set.mem_singleton_iff]
    simp only [mem_sdiff, mem_insert, mem_singleton] at ha hb
    omega
  have h := sumFree_forced_union_cover sumFree_example_base (by decide) (by norm_num) hcov
  rwa [absorptionForced_example,
    show ({5, 8, 9, 12} : Finset ℕ) \ ({8} ∪ {5}) = {9, 12} by decide] at h

/-! ### Examples: the theory-completion statements applied with all their hypotheses -/

section Examples

/-- T-19: in the counterexample the least number of deletions is `2`. -/
example : setAbsorptionCost {4, 7, 9} {11, 13, 16} = 2 :=
  setAbsorption_counterexample.2.2.2.2.2.2.1

/-- The set forms at the example of §1.3 (`T = [13, 16]`): the forced set
is `{8}` (`setAbsorptionForced_Icc`). -/
example : setAbsorptionForced {5, 8, 9, 12} (Icc 13 16) = {8} := by
  rw [setAbsorptionForced_Icc (by norm_num)]
  exact absorptionForced_example

/-- The residual graph of the set form has matching number `1`
(`setAbsorptionGraph_Icc`). -/
example : matchingNumber (setAbsorptionGraph {5, 8, 9, 12} (Icc 13 16)) = 1 := by
  rw [setAbsorptionGraph_Icc (by norm_num)]
  exact matchingNumber_example

/-- The cost of the set form is `2` (`setAbsorptionCost_Icc`). -/
example : setAbsorptionCost {5, 8, 9, 12} (Icc 13 16) = 2 := by
  rw [setAbsorptionCost_Icc]
  exact absorptionCost_example

end Examples

end ClassicalSchur
