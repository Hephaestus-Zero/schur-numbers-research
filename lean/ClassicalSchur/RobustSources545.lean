/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.LockedCore
import ClassicalSchur.ReleasedSources545

/-! Disjoint blockers give lower bounds on the edits within individual source colour classes. -/

namespace ClassicalSchur.Locked545

/-- The other sites of a Schur triple containing `x` are fixed at colour `c`.
The support is a singleton for a double and a pair for three distinct sites. -/
def FixedSourceBlocker (K : List ℕ) (x : ℕ) (c : Fin 6) (B : Finset ℕ) : Prop :=
  (∀ i ∈ B, i ∈ Finset.Icc 1 545 ∧ K[i-1]? = some c.val) ∧
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b ≤ 546 ∧ x ∈ ({a, b, a + b} : Finset ℕ) ∧
    B = ({a, b, a + b} : Finset ℕ).erase x

/-- There are `q` mutually disjoint blocker supports for colour `c`,
each targeting a site in `D`. -/
def DisjointSourceBlockersOn (K : List ℕ) (q : ℕ) (D : Finset ℕ) (c : Fin 6) : Prop :=
  ∃ x : Fin q → ℕ, ∃ B : Fin q → Finset ℕ,
    (∀ j, x j ∈ D ∧ FixedSourceBlocker K (x j) c (B j)) ∧
      Pairwise fun j k => Disjoint (B j) (B k)

/-- There are `q` mutually disjoint blocker supports for colour `c` at `x`. -/
abbrev DisjointSourceBlockers (K : List ℕ) (q x : ℕ) (c : Fin 6) : Prop :=
  DisjointSourceBlockersOn K q {x} c

/-- The triples contained in `S` forbid a colouring of `S` in the palette `R`. -/
def PaletteObstruction (S : Finset ℕ) (R : Finset (Fin 6)) : Prop :=
  ∀ f : ℕ → Fin 6, (∀ x ∈ S, f x ∈ R) → ¬ LockedCore.ProperPins 546 S f

/-- Each exceptional site makes the common set impossible to colour in the
palette. A single outside colour may use blockers shared across the exceptional sites. -/
def RobustReleaseObstruction (K : List ℕ) (q : ℕ) : Prop :=
  ∀ R : Finset (Fin 6), R.card = 3 → ∃ (S D : Finset ℕ) (c : Fin 6),
    c ∉ R ∧ S ⊆ Finset.Icc 1 546 ∧ D ⊆ Finset.Icc 1 546 ∧ D.Nonempty ∧
    (∀ x ∈ D, PaletteObstruction (insert x S) R) ∧
    (∀ x ∈ S, ∀ d ∉ R, DisjointSourceBlockers K q x d) ∧
    (∀ x ∈ D, ∀ d ∉ R, d ≠ c → DisjointSourceBlockers K q x d) ∧
    DisjointSourceBlockersOn K q D c

/-- The common set alone can supply the palette obstruction and every blocker. -/
theorem RobustReleaseObstruction.of_direct {K : List ℕ} {q : ℕ}
    (h : ∀ R : Finset (Fin 6), R.card = 3 → ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 546 ∧
      PaletteObstruction S R ∧ ∀ x ∈ S, ∀ c ∉ R, DisjointSourceBlockers K q x c) :
    RobustReleaseObstruction K q := by
  intro R hR
  obtain ⟨S, hbound, hS, hB⟩ := h R hR
  have houtside : ∃ c : Fin 6, c ∉ R := by
    by_contra! hall
    have hle := Finset.card_le_card (show Finset.univ ⊆ R from fun c _ => hall c)
    simp [hR] at hle
  obtain ⟨c, hc⟩ := houtside
  have hnonempty : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact hS (fun _ => c) (by simp) (fun _ _ _ _ _ ha => by simp at ha)
  obtain ⟨x, hx⟩ := hnonempty
  refine ⟨S, {x}, c, hc, hbound, Finset.singleton_subset_iff.mpr (hbound hx), by simp,
    ?_, hB, ?_, hB x hx c hc⟩
  · intro y hy
    have hyx : y = x := Finset.mem_singleton.mp hy
    subst y
    rwa [Finset.insert_eq_of_mem hx]
  · intro y hy d hd _
    have hyx : y = x := Finset.mem_singleton.mp hy
    subst y
    exact hB x hx d hd

/-- The changed fixed sites carrying source colour `c` in the comparison word `w`. -/
def changedFixedSitesOf (K : List ℕ) (w v : ℕ → Fin 6) (c : Fin 6) : Finset ℕ :=
  (Finset.Icc 1 545).filter fun i => (K[i-1]?).getD 6 < 6 ∧ w i = c ∧ w i ≠ v i

/-- The source colours with at least `q` changed fixed sites. -/
def changedSourceLabelsAtLeast (K : List ℕ) (q : ℕ) (w v : ℕ → Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter fun c => q ≤ (changedFixedSitesOf K w v c).card

theorem FixedSourceBlocker.forces_edit {K : List ℕ} {x : ℕ} {c : Fin 6}
    {B : Finset ℕ} (h : FixedSourceBlocker K x c B) {v : ℕ → Fin 6}
    (hv : SchurColoring 546 v) (hxc : v x = c) : ∃ i ∈ B, v i ≠ c := by
  obtain ⟨_, a, b, ha, hb, hab, hx, rfl⟩ := h
  have hblock : LockedCore.Blocks 546 (({a, b, a + b} : Finset ℕ).erase x)
      (fun _ => c) x (v x) :=
    ⟨a, b, ha, hb, hab, hx, fun _ hi hne => ⟨Finset.mem_erase.mpr ⟨hne, hi⟩, hxc.symm⟩⟩
  obtain ⟨i, hi, _, _⟩ := hblock.other_edit hv
  exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩

private theorem DisjointSourceBlockersOn.card_le {K : List ℕ} {q : ℕ}
    {D : Finset ℕ} {c : Fin 6} (h : DisjointSourceBlockersOn K q D c)
    {w v : ℕ → Fin 6} (hw : Completes K w) (hv : SchurColoring 546 v)
    (hvc : ∀ x ∈ D, v x = c) :
    q ≤ (changedFixedSitesOf K w v c).card := by
  obtain ⟨x, B, hB, hdisj⟩ := h
  choose i hiB hne using fun j => (hB j).2.forces_edit hv (hvc (x j) (hB j).1)
  have hinj : Function.Injective i := by
    intro j k hij
    by_contra hjk
    apply Finset.disjoint_left.mp (hdisj hjk) (hiB j)
    rw [hij]
    exact hiB k
  have hsub : Finset.univ.image i ⊆ changedFixedSitesOf K w v c := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hi, hK⟩ := (hB j).2.1 (i j) (hiB j)
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    have hwi : w (i j) = c := Fin.ext (hw _ _ hlo hhi hK c.isLt)
    exact Finset.mem_filter.mpr
      ⟨hi, by simp [hK], hwi, fun he => hne j (he.symm.trans hwi)⟩
  calc
    q = (Finset.univ.image i).card := by simp [Finset.card_image_of_injective _ hinj]
    _ ≤ (changedFixedSitesOf K w v c).card := Finset.card_le_card hsub

private theorem RobustReleaseObstruction.adopted_blockers {K : List ℕ} {q : ℕ}
    (h : RobustReleaseObstruction K q) {R : Finset (Fin 6)} (hR : R.card = 3)
    {v : ℕ → Fin 6} (hv : SchurColoring 546 v) :
    ∃ c ∉ R, ∃ D : Finset ℕ, DisjointSourceBlockersOn K q D c ∧ ∀ x ∈ D, v x = c := by
  obtain ⟨S, D, c, hc, _, _, _, hS, hSB, hDB, hDC⟩ := h R hR
  by_contra hnone
  have hproper (U : Finset ℕ) : LockedCore.ProperPins 546 U v :=
    fun a b ha hb hab _ _ _ => hv a b ha hb hab
  have hSR : ∀ x ∈ S, v x ∈ R := by
    intro x hx
    by_contra hxc
    exact hnone ⟨v x, hxc, {x}, hSB x hx (v x) hxc, by simp⟩
  have hDc : ∀ x ∈ D, v x = c := by
    intro x hx
    have hxR : v x ∉ R := by
      intro hxc
      refine hS x hx v ?_ (hproper (insert x S))
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hxc
      · exact hSR y hy
    by_contra hxc
    exact hnone ⟨v x, hxR, {x}, hDB x hx (v x) hxR hxc, by simp⟩
  exact hnone ⟨c, hc, D, hDC, hDc⟩

/-- At least four source classes must each change at least `q` fixed positions. -/
theorem changedSourceLabelsAtLeast_ge_four {K : List ℕ} {q : ℕ} {w v : ℕ → Fin 6}
    (h : RobustReleaseObstruction K q) (hw : Completes K w) (hv : SchurColoring 546 v) :
    4 ≤ (changedSourceLabelsAtLeast K q w v).card := by
  by_contra! hcard
  obtain ⟨R, hsub, _, hR⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (changedSourceLabelsAtLeast K q w v)) (Nat.le_of_lt_succ hcard)
    (show 3 ≤ (Finset.univ : Finset (Fin 6)).card by simp)
  obtain ⟨c, hc, _, hB, hvc⟩ := h.adopted_blockers hR hv
  exact hc (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.card_le hw hv hvc⟩))

/-- The same per-class lower bound holds after any relabelling of the seed. -/
theorem changedSourceLabelsAtLeast_ge_four_perm {K : List ℕ} {q : ℕ} {w v : ℕ → Fin 6}
    (h : RobustReleaseObstruction K q) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) : 4 ≤ (changedSourceLabelsAtLeast K q (π ∘ w) v).card := by
  refine le_trans (changedSourceLabelsAtLeast_ge_four h hw (hv.comp_perm π.symm)) ?_
  rw [← Finset.card_image_of_injective _ π.injective]
  apply Finset.card_le_card
  intro c hc
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
  have hsites : changedFixedSitesOf K (π ∘ w) v (π d) =
      changedFixedSitesOf K w (π.symm ∘ v) d := by
    apply Finset.filter_congr
    intro i _
    exact and_congr_right fun _ =>
      and_congr π.injective.eq_iff (not_congr π.eq_symm_apply.symm)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsites.symm ▸ (Finset.mem_filter.mp hd).2⟩

/-- A positive number of disjoint blockers suffices for the ordinary release obstruction. -/
theorem RobustReleaseObstruction.releaseObstruction {K : List ℕ} {q : ℕ}
    (h : RobustReleaseObstruction K q) (hq : 0 < q) : ReleaseObstruction K 3 := by
  intro R hR v hv hagree
  obtain ⟨c, hc, D, ⟨x, B, hB, _⟩, hvc⟩ := h.adopted_blockers hR hv
  let j : Fin q := ⟨0, hq⟩
  obtain ⟨i, hi, hne⟩ := (hB j).2.forces_edit hv (hvc (x j) (hB j).1)
  obtain ⟨his, hK⟩ := (hB j).2.1 i hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp his
  exact hne (hagree i c.val hlo hhi hK c.isLt hc)

end ClassicalSchur.Locked545
