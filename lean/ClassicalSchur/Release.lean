/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.LockedCore

/-!
# Recolouring selected source colours

With all other old sites fixed, first choose which released sites take
frozen colours. Only inclusion-maximal feasible sets of such sites need
to be considered. The remaining problem uses the released colours alone.
-/

namespace ClassicalSchur.Release

open Finset LockedCore

variable {n N : ℕ} {w v : ℕ → Fin n} {R : Finset (Fin n)} {D E : Finset ℕ} {j : Fin n}

/-- Old sites with a colour in the released palette. -/
def sites (N : ℕ) (w : ℕ → Fin n) (R : Finset (Fin n)) : Finset ℕ :=
  (Icc 1 N).filter fun i => w i ∈ R

/-- Sites whose colours lie outside R must keep their colours. -/
def Freezes (N : ℕ) (w v : ℕ → Fin n) (R : Finset (Fin n)) : Prop :=
  ∀ i ∈ Icc 1 N, w i ∉ R → v i = w i

/-- A repair can use any destination colour at each released site.
The colour at the new endpoint is fixed separately. -/
def Repair (N : ℕ) (w : ℕ → Fin n) (R : Finset (Fin n)) (j : Fin n) : Prop :=
  ∃ v, SchurColoring (N+1) v ∧ Freezes N w v R ∧ v (N+1) = j

/-- D can be moved to frozen colours simultaneously, keeping all other old sites. -/
def Feasible (N : ℕ) (w : ℕ → Fin n) (R : Finset (Fin n)) (D : Finset ℕ) : Prop :=
  D ⊆ sites N w R ∧ ∃ f, SchurColoring N f ∧ (∀ i ∈ D, f i ∉ R) ∧
    ∀ i ∈ Icc 1 N, i ∉ D → f i = w i

/-- Maximal by inclusion of sites. A larger set may use different colours. -/
def MaximalTransfer (N : ℕ) (w : ℕ → Fin n) (R : Finset (Fin n)) (D : Finset ℕ) : Prop :=
  Feasible N w R D ∧ ∀ E, Feasible N w R E → D ⊆ E → E ⊆ D

/-- Only the released palette remains available on these sites. -/
def rest (N : ℕ) (w : ℕ → Fin n) (R : Finset (Fin n)) (D : Finset ℕ) : Finset ℕ :=
  insert (N+1) (sites N w R \ D)

/-- A Schur colouring of the remaining sites in R with endpoint colour j. -/
def Residual (N : ℕ) (w : ℕ → Fin n) (R : Finset (Fin n)) (D : Finset ℕ) (j : Fin n) : Prop :=
  ∃ g, ProperPins (N+1) (rest N w R D) g ∧
    (∀ i ∈ rest N w R D, g i ∈ R) ∧ g (N+1) = j

/-- An individual change is legal precisely when there is no blocking sum. -/
theorem update_iff_unblocked (hw : SchurColoring N w)
    (i : ℕ) (d : Fin n) :
    SchurColoring N (Function.update w i d) ↔ ¬ LockedCore.Blocks N (Finset.Icc 1 N) w i d := by
  constructor
  · intro hu hb
    have hblock : LockedCore.Blocks N (Finset.Icc 1 N) w i (Function.update w i d i) := by
      simpa only [Function.update_self] using hb
    obtain ⟨j, hj, hji, _⟩ := hblock.other_edit hu
    exact (Finset.mem_filter.mp hj).2 (Function.update_of_ne hji d w)
  · intro hu x y hx hy hxy hsame hsum
    by_cases hi : i ∈ ({x, y, x + y} : Finset ℕ)
    · apply hu
      have hcol (j : ℕ) (hj : j ∈ ({x, y, x + y} : Finset ℕ)) :
          Function.update w i d j = Function.update w i d x := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · rfl
        · exact hsame.symm
        · exact hsum
      have htarget : d = Function.update w i d x := by
        simpa only [Function.update_self] using hcol i hi
      refine ⟨x, y, hx, hy, hxy, hi, fun j hj hji ↦ ⟨?_, ?_⟩⟩
      · rw [Finset.mem_Icc]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> omega
      · simpa only [Function.update_of_ne hji] using (hcol j hj).trans htarget.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [Function.update_of_ne (Ne.symm hi.1), Function.update_of_ne (Ne.symm hi.2.1)] at hsame
      rw [Function.update_of_ne (Ne.symm hi.2.2), Function.update_of_ne (Ne.symm hi.1)] at hsum
      exact hw x y hx hy hxy hsame hsum

/-- A frozen endpoint in a repair already extends the source without any old edits. -/
theorem endpoint_mem_or_extends
    (hw : SchurColoring N w) (hv : SchurColoring (N+1) v)
    (hf : Freezes N w v R) :
    v (N+1) ∈ R ∨ SchurColoring (N+1) (Function.update w (N+1) (v (N+1))) := by
  by_cases hR : v (N+1) ∈ R
  · exact Or.inl hR
  · right
    intro x y hx hy hxy hsame hsum
    have hxn : x ≠ N+1 := by omega
    have hyn : y ≠ N+1 := by omega
    rw [Function.update_of_ne hxn, Function.update_of_ne hyn] at hsame
    by_cases he : x + y = N+1
    · rw [he, Function.update_self, Function.update_of_ne hxn] at hsum
      have hfx : v x = w x := hf x (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by
        rw [← hsum]
        exact hR)
      have hfy : v y = w y := hf y (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by
        rw [← hsame, ← hsum]
        exact hR)
      exact hv x y hx hy hxy (hfx.trans (hsame.trans hfy.symm)) (by rwa [he, hfx])
    · rw [Function.update_of_ne he, Function.update_of_ne hxn] at hsum
      exact hw x y hx hy (by omega) hsame hsum

private theorem fullPins (hw : SchurColoring N w) : ProperPins N (Icc 1 N) w :=
  fun x y hx hy hxy _ _ _ => hw x y hx hy hxy

/-- Swapping two released colours takes a repair to the chosen endpoint colour. -/
theorem Repair.changeEndpoint {k : Fin n} (h : Repair N w R j) (hj : j ∈ R) (hk : k ∈ R) :
    Repair N w R k := by
  obtain ⟨v, hv, hf, hend⟩ := h
  refine ⟨Equiv.swap j k ∘ v, hv.comp_perm (Equiv.swap j k), ?_, ?_⟩
  · intro i hi houtside
    rw [Function.comp_apply, hf i hi houtside]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => houtside (by simpa only [h] using hj))
      (fun h => houtside (by simpa only [h] using hk))
  · simp only [Function.comp_apply, hend, Equiv.swap_apply_left]

/-- If direct extensions outside the release fail, any repair can use a chosen
released colour at the endpoint. -/
theorem exists_repair_iff_representative {k : Fin n} (hw : SchurColoring N w) (hk : k ∈ R)
    (hblocked : ∀ d ∉ R, ¬ SchurColoring (N+1) (Function.update w (N+1) d)) :
    (∃ d, Repair N w R d) ↔ Repair N w R k := by
  refine ⟨?_, fun h => ⟨k, h⟩⟩
  rintro ⟨d, v, hv, hf, hend⟩
  have hd : d ∈ R := by
    rcases endpoint_mem_or_extends hw hv hf with hmem | hext
    · simpa only [hend] using hmem
    · by_contra hnot
      exact hblocked d hnot (by simpa only [hend] using hext)
  exact (show Repair N w R d from ⟨v, hv, hf, hend⟩).changeEndpoint hd hk

/-- Each colour class is inherited from one of the two proper partial colourings. -/
private theorem combine {u : ℕ → Fin n} (hw : ProperPins N D w) (hv : ProperPins N E v)
    (hr : ∀ i ∈ Icc 1 N, u i ∈ R → i ∈ D ∧ w i = u i)
    (hf : ∀ i ∈ Icc 1 N, u i ∉ R → i ∈ E ∧ v i = u i) : SchurColoring N u := by
  intro x y hx hy hxy h₁ h₂
  have hx' : x ∈ Icc 1 N := mem_Icc.mpr ⟨hx, by omega⟩
  have hy' : y ∈ Icc 1 N := mem_Icc.mpr ⟨hy, by omega⟩
  have hz' : x+y ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, hxy⟩
  have bad {P : Finset ℕ} {f : ℕ → Fin n} (hp : ProperPins N P f)
      (ht : ∀ i ∈ Icc 1 N, u i = u x → i ∈ P ∧ f i = u i) : False := by
    obtain ⟨px, ex⟩ := ht x hx' rfl
    obtain ⟨py, ey⟩ := ht y hy' h₁.symm
    obtain ⟨pz, ez⟩ := ht _ hz' h₂
    exact hp x y hx hy hxy px py pz (by rw [ex, ey, h₁]) (by rw [ez, ex, h₂])
  by_cases h : u x ∈ R
  · exact bad hw fun i hi he => hr i hi (he.symm ▸ h)
  · exact bad hv fun i hi he => hf i hi (he.symm ▸ h)

/-- Copying any subset of the changes into frozen colours preserves
properness on the old interval. -/
theorem copy_frozen (hw : SchurColoring N w) (hv : SchurColoring N v)
    (hf : Freezes N w v R) (hD : ∀ i ∈ D, v i ∉ R) :
    SchurColoring N (fun i => if i ∈ D then v i else w i) := by
  refine combine (R := R) (fullPins hw) (fullPins hv) ?_ ?_
  · intro i hi hc
    split_ifs at hc ⊢ with h
    · exact (hD i h hc).elim
    · exact ⟨hi, rfl⟩
  · intro i hi hc
    split_ifs at hc ⊢ with h
    · exact ⟨hi, rfl⟩
    · exact ⟨hi, hf i hi hc⟩

theorem feasible_of_frozen (hw : SchurColoring N w) (hv : SchurColoring N v)
    (hf : Freezes N w v R) (hs : D ⊆ sites N w R) (hd : ∀ i ∈ D, v i ∉ R) :
    Feasible N w R D :=
  ⟨hs, _, copy_frozen hw hv hf hd, fun i hi => by simpa [hi] using hd i hi,
    fun i _ hi => by simp [hi]⟩

/-- A feasible set stays feasible on deleting sites. -/
theorem Feasible.subset (hd : Feasible N w R D) (hw : SchurColoring N w) (he : E ⊆ D) :
    Feasible N w R E := by
  obtain ⟨hs, f, hp, hf, hrest⟩ := hd
  exact feasible_of_frozen hw hp
    (fun i hi h => hrest i hi (fun hD => h (mem_filter.mp (hs hD)).2))
    (he.trans hs) (fun i hi => hf i (he hi))

/-- Every feasible transfer can be enlarged to a maximal one. Maximize
cardinality only among supersets of the specified transfer. -/
theorem Feasible.enlarge (hd : Feasible N w R D) :
    ∃ E, D ⊆ E ∧ MaximalTransfer N w R E := by
  classical
  let C := (sites N w R).powerset.filter fun E => D ⊆ E ∧ Feasible N w R E
  have hD : D ∈ C := mem_filter.mpr ⟨mem_powerset.mpr hd.1, Subset.rfl, hd⟩
  obtain ⟨E, he, hmax⟩ := C.exists_max_image Finset.card ⟨D, hD⟩
  obtain ⟨_, hde, hfe⟩ := mem_filter.mp he
  refine ⟨E, hde, hfe, ?_⟩
  intro S hs hes
  have hS : S ∈ C := mem_filter.mpr ⟨mem_powerset.mpr hs.1, hde.trans hes, hs⟩
  exact (eq_of_subset_of_card_le hes (hmax S hS)).symm.subset

/-- Moving more sites out of the residual problem preserves a solution. -/
theorem Residual.mono (hd : Residual N w R D j) (hde : D ⊆ E) : Residual N w R E j := by
  obtain ⟨g, hg, hR, hj⟩ := hd
  have hs : rest N w R E ⊆ rest N w R D := by
    intro i hi
    simp only [rest, mem_insert, mem_sdiff] at hi ⊢
    exact hi.imp_right fun h => ⟨h.1, fun hD => h.2 (hde hD)⟩
  exact ⟨g, hg.mono hs, fun i hi => hR i (hs hi), hj⟩

/-- The released sites sent to frozen colours give a feasible transfer.
Any larger feasible transfer leaves a subproblem of the original repair. -/
theorem Repair.decompose (h : Repair N w R j) (hw : SchurColoring N w) (hj : j ∈ R) :
    ∃ D, MaximalTransfer N w R D ∧ Residual N w R D j := by
  obtain ⟨v, hv, hf, he⟩ := h
  let D := (sites N w R).filter fun i => v i ∉ R
  have hd : Feasible N w R D :=
    feasible_of_frozen hw (hv.mono (Nat.le_succ N)) hf (filter_subset _ _)
      (fun _ hi => (mem_filter.mp hi).2)
  have hres : Residual N w R D j := by
    refine ⟨v, fun x y hx hy hxy _ _ _ => hv x y hx hy hxy, ?_, he⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hrem
    · exact he.symm ▸ hj
    · obtain ⟨hrel, hn⟩ := mem_sdiff.mp hrem
      exact Classical.byContradiction fun hnot => hn (mem_filter.mpr ⟨hrel, hnot⟩)
  obtain ⟨E, hde, hE⟩ := hd.enlarge
  exact ⟨E, hE, hres.mono hde⟩

/-- A feasible transfer and an R-colouring of the remaining sites can be
combined without creating a sum across the two disjoint palettes. -/
theorem Feasible.repair (hd : Feasible N w R D) (hr : Residual N w R D j) :
    Repair N w R j := by
  obtain ⟨hs, f, hp, hf, hkeep⟩ := hd
  obtain ⟨g, hg, hR, hj⟩ := hr
  let S := rest N w R D
  have hlast : N+1 ∈ S := mem_insert_self _ _
  have hfo : ProperPins (N+1) (Icc 1 N) f :=
    fun x y hx hy _ _ _ hz => hp x y hx hy (mem_Icc.mp hz).2
  have outside (i : ℕ) (hi : i ∈ Icc 1 (N+1)) (ho : i ∉ S) :
      i ∈ Icc 1 N ∧ f i ∉ R := by
    have hne : i ≠ N+1 := fun he => ho (he.symm ▸ hlast)
    have old : i ∈ Icc 1 N := by
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨hlo, by omega⟩
    refine ⟨old, ?_⟩
    by_cases hm : i ∈ D
    · exact hf i hm
    · rw [hkeep i old hm]
      exact fun h => ho (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_filter.mpr ⟨old, h⟩, hm⟩))
  refine ⟨fun i => if i ∈ S then g i else f i, ?_, ?_, by simpa [hlast] using hj⟩
  · refine combine (R := R) hg hfo ?_ ?_
    · intro i hi hc
      split_ifs at hc ⊢ with h
      · exact ⟨h, rfl⟩
      · exact ((outside i hi h).2 hc).elim
    · intro i hi hc
      split_ifs at hc ⊢ with h
      · exact (hc (hR i h)).elim
      · exact ⟨(outside i hi h).1, rfl⟩
  · intro i hi hnot
    have hns : i ∉ sites N w R := fun h => hnot (mem_filter.mp h).2
    have hn : i ∉ S := by
      intro h
      rcases mem_insert.mp h with he | h
      · have := (mem_Icc.mp hi).2
        omega
      · exact hns (mem_sdiff.mp h).1
    simpa [hn] using hkeep i hi (fun h => hns (hs h))

/-- For a released endpoint colour, inclusion-maximal transfers suffice. -/
theorem repair_iff_maximal (hw : SchurColoring N w) (hj : j ∈ R) :
    Repair N w R j ↔ ∃ D, MaximalTransfer N w R D ∧ Residual N w R D j :=
  ⟨fun h => h.decompose hw hj, fun ⟨_, hm, hr⟩ => hm.1.repair hr⟩

/-- A frozen endpoint can be handled directly. For a released endpoint
only maximal transfers have to be tested. -/
theorem repair_iff (hw : SchurColoring N w) :
    Repair N w R j ↔ SchurColoring (N+1) (Function.update w (N+1) j) ∨
      (j ∈ R ∧ ∃ D, MaximalTransfer N w R D ∧ Residual N w R D j) := by
  constructor
  · intro h
    by_cases hj : j ∈ R
    · exact Or.inr ⟨hj, h.decompose hw hj⟩
    obtain ⟨v, hv, hf, rfl⟩ := h
    exact Or.inl ((endpoint_mem_or_extends hw hv hf).resolve_left hj)
  · rintro (h | ⟨_, D, hm, hr⟩)
    · refine ⟨_, h, ?_, Function.update_self _ _ _⟩
      intro i hi _
      have := (mem_Icc.mp hi).2
      exact Function.update_of_ne (by omega) _ _
    · exact hm.1.repair hr

/-- Old released sites with at least one individually possible frozen colour. -/
noncomputable def candidates (N : ℕ) (w : ℕ → Fin n) (R : Finset (Fin n)) : Finset ℕ := by
  classical
  exact (sites N w R).filter fun i => ∃ d ∉ R, SchurColoring N (Function.update w i d)

theorem Feasible.subset_candidates (hd : Feasible N w R D) (hw : SchurColoring N w) :
    D ⊆ candidates N w R := by
  classical
  obtain ⟨hs, f, hp, hf, hkeep⟩ := hd
  intro i hi
  refine mem_filter.mpr ⟨hs hi, f i, hf i hi, (update_iff_unblocked hw i (f i)).mpr ?_⟩
  intro hb
  obtain ⟨k, hk, _, he⟩ := hb.other_edit hp
  obtain ⟨hki, hne⟩ := mem_filter.mp hk
  apply hne
  apply hkeep k hki
  intro hkd
  exact hf i hi (he ▸ (mem_filter.mp (hs hkd)).2)

/-- An individually movable site belongs to some inclusion-maximal feasible transfer. -/
theorem mem_candidates_iff_exists_maximalTransfer (hw : SchurColoring N w) {i : ℕ} :
    i ∈ candidates N w R ↔ ∃ D, MaximalTransfer N w R D ∧ i ∈ D := by
  classical
  constructor
  · intro hi
    obtain ⟨hsite, d, hd, hproper⟩ := mem_filter.mp hi
    have hsingleton : Feasible N w R {i} := by
      refine ⟨singleton_subset_iff.mpr hsite, Function.update w i d, hproper, ?_, ?_⟩
      · intro k hk
        rcases mem_singleton.mp hk with rfl
        simpa only [Function.update_self] using hd
      · intro k _ hk
        exact Function.update_of_ne (fun h => hk (mem_singleton.mpr h)) d w
    obtain ⟨D, hsub, hmax⟩ := hsingleton.enlarge
    exact ⟨D, hmax, hsub (mem_singleton_self _)⟩
  · rintro ⟨D, hmax, hi⟩
    exact hmax.1.subset_candidates hw hi

/-- Jointly feasible candidates form the unique inclusion-maximal transfer. -/
theorem feasible_candidates_iff_unique_maximalTransfer (hw : SchurColoring N w) :
    Feasible N w R (candidates N w R) ↔ ∃! D, MaximalTransfer N w R D := by
  classical
  constructor
  · intro h
    refine ⟨candidates N w R, ⟨h, ?_⟩, ?_⟩
    · intro E hE _
      exact hE.subset_candidates hw
    · intro E hE
      have hsub := hE.1.subset_candidates hw
      exact Subset.antisymm hsub (hE.2 _ h hsub)
  · rintro ⟨D, hD, hunique⟩
    have hsub : candidates N w R ⊆ D := by
      intro i hi
      obtain ⟨E, hE, hiE⟩ := (mem_candidates_iff_exists_maximalTransfer hw).mp hi
      rwa [← hunique E hE]
    exact hD.1.subset hw hsub

/-- Failure after deleting all individually movable sites rules out any repair. -/
theorem Repair.residual_candidates (h : Repair N w R j) (hw : SchurColoring N w) (hj : j ∈ R) :
    Residual N w R (candidates N w R) j := by
  obtain ⟨_, hm, hr⟩ := h.decompose hw hj
  exact hr.mono (hm.1.subset_candidates hw)

/-- If all candidates can move simultaneously, a single residual problem suffices. -/
theorem repair_iff_residual_candidates (hw : SchurColoring N w) (hj : j ∈ R)
    (h : Feasible N w R (candidates N w R)) :
    Repair N w R j ↔ Residual N w R (candidates N w R) j :=
  ⟨fun hr => hr.residual_candidates hw hj, h.repair⟩

/-! ## Counting individual changes -/

private theorem count_by_member {α β : Type*} (A : Finset α) (B : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] (n : ℕ)
    (h : ∀ b ∈ B, (A.filter fun a => r a b).card = n) :
    ∑ a ∈ A, (B.filter fun b => r a b).card = n * B.card := by
  simp only [Finset.card_filter] at h ⊢
  rw [Finset.sum_comm, Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

private theorem four_masks : ∀ a b : Fin 6, a ≠ b →
    (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter
      fun R => a ∈ R ∧ b ∉ R).card = 4 := by
  decide +kernel

private theorem ten_masks : ∀ a : Fin 6,
    (((Finset.univ : Finset (Fin 6)).powersetCard 4).filter fun R => a ∈ R).card = 10 := by
  decide +kernel

/-- Each change of colour crosses from the released to the frozen palette
for exactly four of the fifteen four-colour choices. -/
theorem sum_crossing_changes (w : ℕ → Fin 6) (M : Finset (ℕ × Fin 6))
    (hm : ∀ p ∈ M, w p.1 ≠ p.2) :
    ∑ R ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
      (M.filter fun p => w p.1 ∈ R ∧ p.2 ∉ R).card = 4 * M.card :=
  count_by_member _ M (fun R p => w p.1 ∈ R ∧ p.2 ∉ R) 4
    (fun p hp => four_masks _ _ (hm p hp))

/-- Each site belongs to ten of the fifteen four-colour choices. -/
theorem sum_released_sites (w : ℕ → Fin 6) (S : Finset ℕ) :
    ∑ R ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4,
      (S.filter fun i => w i ∈ R).card = 10 * S.card :=
  count_by_member _ S (fun R i => w i ∈ R) 10 (fun i _ => ten_masks (w i))

/-- Directed one-site changes. Two options at the same site count separately. -/
noncomputable def changes (N : ℕ) (w : ℕ → Fin n) : Finset (ℕ × Fin n) := by
  classical
  exact ((Icc 1 N) ×ˢ univ).filter fun p =>
    w p.1 ≠ p.2 ∧ SchurColoring N (Function.update w p.1 p.2)

/-- Directed changes from a released colour to a frozen one. -/
noncomputable def crossing (N : ℕ) (w : ℕ → Fin n) (R : Finset (Fin n)) :
    Finset (ℕ × Fin n) :=
  (changes N w).filter fun p => w p.1 ∈ R ∧ p.2 ∉ R

/-- Forgetting target colours gives exactly the candidate sites. -/
theorem image_crossing (N : ℕ) (w : ℕ → Fin n) (R : Finset (Fin n)) :
    (crossing N w R).image Prod.fst = candidates N w R := by
  classical
  ext i
  simp only [crossing, changes, candidates, sites, mem_image, Prod.exists, mem_filter,
    mem_product, mem_univ, and_true]
  constructor
  · rintro ⟨a, d, ⟨⟨hi, _, hp⟩, ha, hd⟩, rfl⟩
    exact ⟨⟨hi, ha⟩, d, hd, hp⟩
  · rintro ⟨⟨hi, ha⟩, d, hd, hp⟩
    exact ⟨i, d, ⟨⟨hi, fun h => hd (h ▸ ha), hp⟩, ha, hd⟩, rfl⟩

theorem sum_crossing (N : ℕ) (w : ℕ → Fin 6) :
    ∑ R ∈ (univ : Finset (Fin 6)).powersetCard 4, (crossing N w R).card =
      4 * (changes N w).card := by
  classical
  exact sum_crossing_changes w (changes N w) fun _ hp => (mem_filter.mp hp).2.1

end ClassicalSchur.Release
