/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules

/-!
# Locked partial Schur colourings

The deletion and recolouring arguments from `locked.md` in the
2026-12-17 S(6) early-witness audit, for arbitrary lengths and colour counts.
The support records the assigned sites. The colouring supplies their labels.
-/

namespace ClassicalSchur.LockedCore

variable {n N : ℕ} {P Q : Finset ℕ} {w f : ℕ → Fin n}

/-- A triple that would forbid colour `c` at site `i` if its other sites
retained their pinned colours. Using a finset includes both kinds of doubles. -/
def Blocks (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) (i : ℕ) (c : Fin n) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧ i ∈ ({x, y, x + y} : Finset ℕ) ∧
    ∀ j ∈ ({x, y, x + y} : Finset ℕ), j ≠ i → j ∈ P ∧ w j = c

def LockedAt (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) (i : ℕ) : Prop :=
  ∀ c : Fin n, c ≠ w i → Blocks N P w i c

def Locked (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) : Prop :=
  ∀ i ∈ P, LockedAt N P w i

/-- Properness on triples all of whose sites are assigned. -/
def ProperPins (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → x + y ≤ N → x ∈ P → y ∈ P → x + y ∈ P →
    w x = w y → w (x + y) ≠ w x

theorem ProperPins.mono (h : ProperPins N P w) (hQP : Q ⊆ P) : ProperPins N Q w :=
  fun x y hx hy hxy hxp hyp hxyp => h x y hx hy hxy (hQP hxp) (hQP hyp) (hQP hxyp)

theorem Blocks.mono (h : Blocks N Q w i c) (hQP : Q ⊆ P) : Blocks N P w i c := by
  obtain ⟨x, y, hx, hy, hxy, hi, hpins⟩ := h
  refine ⟨x, y, hx, hy, hxy, hi, fun j hj hji => ?_⟩
  obtain ⟨hjQ, hwj⟩ := hpins j hj hji
  exact ⟨hQP hjQ, hwj⟩

theorem LockedAt.mono (h : LockedAt N Q w i) (hQP : Q ⊆ P) : LockedAt N P w i :=
  fun c hc => (h c hc).mono hQP

/-- Removing an unlocked site retains every locked subpattern of the pins. -/
theorem subset_erase_of_not_lockedAt (hQP : Q ⊆ P) (hQ : Locked N Q w)
    (hi : ¬ LockedAt N P w i) : Q ⊆ P.erase i := by
  intro j hj
  refine Finset.mem_erase.mpr ⟨?_, hQP hj⟩
  rintro rfl
  exact hi ((hQ j hj).mono hQP)

/-- One round of simultaneous deletion of all unlocked sites. -/
noncomputable def peel (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) : Finset ℕ := by
  classical
  exact P.filter (LockedAt N P w)

theorem peel_subset (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) : peel N P w ⊆ P := by
  classical
  exact Finset.filter_subset _ _

theorem subset_peel (hQP : Q ⊆ P) (hQ : Locked N Q w) : Q ⊆ peel N P w := by
  classical
  intro i hi
  exact Finset.mem_filter.mpr ⟨hQP hi, (hQ i hi).mono hQP⟩

theorem locked_of_peel_eq (h : peel N P w = P) : Locked N P w := by
  classical
  intro i hi
  have hm : i ∈ peel N P w := h.symm ▸ hi
  exact (Finset.mem_filter.mp hm).2

/-- Iterate deletion to a fixed point. Every continuing round strictly reduces the support. -/
noncomputable def core (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) : Finset ℕ :=
  if _h : peel N P w = P then P else core N (peel N P w) w
termination_by P.card
decreasing_by exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨peel_subset _ _ _, _h⟩)

/-- The output is a locked subset containing every locked subset of the initial support. -/
theorem core_spec (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) :
    core N P w ⊆ P ∧ Locked N (core N P w) w ∧
      ∀ Q ⊆ P, Locked N Q w → Q ⊆ core N P w := by
  rw [core]
  split_ifs with h
  · exact ⟨subset_rfl, locked_of_peel_eq h, fun _ hQP _ => hQP⟩
  · obtain ⟨hsub, hlocked, hgreatest⟩ := core_spec N (peel N P w) w
    exact ⟨hsub.trans (peel_subset _ _ _), hlocked,
      fun Q hQP hQ => hgreatest Q (subset_peel hQP hQ) hQ⟩
termination_by P.card
decreasing_by exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨peel_subset _ _ _, h⟩)

theorem ProperPins.core (h : ProperPins N P w) : ProperPins N (core N P w) w :=
  h.mono (core_spec N P w).1

/-- The changed sites of a colouring relative to the pinned labels. -/
def edits (P : Finset ℕ) (w f : ℕ → Fin n) : Finset ℕ :=
  P.filter fun i => f i ≠ w i

theorem edits_mono (hQP : Q ⊆ P) : edits Q w f ⊆ edits P w f :=
  Finset.filter_subset_filter _ hQP

/-- Adopting a blocked colour in a proper colouring forces a different pin of that
old colour to change as well. -/
theorem Blocks.other_edit (h : Blocks N P w i (f i)) (hf : SchurColoring N f) :
    ∃ j ∈ edits P w f, j ≠ i ∧ w j = f i := by
  obtain ⟨x, y, hx, hy, hxy, _, hpins⟩ := h
  by_contra! hnone
  have hcol (j : ℕ) (hj : j ∈ ({x, y, x + y} : Finset ℕ)) : f j = f i := by
    by_cases hji : j = i
    · rw [hji]
    · obtain ⟨hjP, hwj⟩ := hpins j hj hji
      by_contra! hne
      exact (hnone j (Finset.mem_filter.mpr ⟨hjP, hwj ▸ hne⟩) hji) hwj
  have hxcol := hcol x (by simp)
  have hycol := hcol y (by simp)
  have hxycol := hcol (x + y) (by simp)
  exact hf x y hx hy hxy (hxcol.trans hycol.symm) (hxycol.trans hxcol.symm)

/-- Any proper colouring that changes at most one locked pin preserves every pin. -/
theorem Locked.agree_of_card_edits_le_one (hP : Locked N P w) (hf : SchurColoring N f)
    (hcard : (edits P w f).card ≤ 1) : ∀ i ∈ P, f i = w i := by
  intro i hi
  by_contra! hne
  have hiEdit : i ∈ edits P w f := Finset.mem_filter.mpr ⟨hi, hne⟩
  obtain ⟨j, hjEdit, hji, _⟩ := ((hP i hi) (f i) hne).other_edit hf
  exact hji (Finset.card_le_one.mp hcard j hjEdit i hiEdit)

/-- Fixed-length edits of a completion preserve the core if at most one site changes. -/
theorem agree_on_core_of_card_edits_le_one {v : ℕ → Fin n} (hP : P ⊆ Finset.Icc 1 N)
    (hw : ∀ i ∈ P, w i = v i) (hf : SchurColoring N f)
    (hcard : (edits (Finset.Icc 1 N) w f).card ≤ 1) :
    ∀ i ∈ core N P v, f i = v i := by
  obtain ⟨hsub, hlocked, _⟩ := core_spec N P v
  apply hlocked.agree_of_card_edits_le_one hf
  refine le_trans (Finset.card_le_card ?_) hcard
  intro i hi
  obtain ⟨hiCore, hiNe⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hP (hsub hiCore), (hw i (hsub hiCore)).symm ▸ hiNe⟩

/-- Pairwise disjoint blocker supports for one proposed new colour require as many
changes in the old class of that colour. The set `U` may exclude immutable sites. -/
theorem card_le_edits_of_disjoint_blockers {ι : Type*} {I : Finset ι}
    {support : ι → Finset ℕ} {U : Finset ℕ} (hf : SchurColoring N f)
    (hEdits : edits P w f ⊆ U)
    (hsub : ∀ a ∈ I, support a ⊆ P)
    (hblock : ∀ a ∈ I, Blocks N (support a) w i (f i))
    (hdisj : (I : Set ι).PairwiseDisjoint fun a => support a ∩ U) :
    I.card ≤ ((edits P w f).filter fun j => w j = f i).card := by
  classical
  have hexists (a : I) : ∃ j, j ∈ support a.1 ∩ U ∧ j ∈ edits P w f ∧ w j = f i := by
    obtain ⟨j, hj, _, hc⟩ := (hblock a.1 a.2).other_edit hf
    have hjP := edits_mono (w := w) (f := f) (hsub a.1 a.2) hj
    exact ⟨j, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).1, hEdits hjP⟩, hjP, hc⟩
  choose pick hpick using hexists
  let pickEdit (a : I) : {j // j ∈ (edits P w f).filter fun j => w j = f i} :=
    ⟨pick a, Finset.mem_filter.mpr (hpick a).2⟩
  apply Finset.card_le_card_of_injective (f := pickEdit)
  intro a b heq
  by_contra! hab
  have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have heq' : pick a = pick b := congrArg Subtype.val heq
  exact Finset.disjoint_left.mp (hdisj a.2 b.2 hab') (hpick a).1 (heq' ▸ (hpick b).1)

/-- A certificate at radius `r` excludes all nonempty changes on the pins of a
proper colouring whose number of pin changes is at most `r`. -/
def RadiusBound (N : ℕ) (P : Finset ℕ) (w : ℕ → Fin n) (r : ℕ) : Prop :=
  ∀ f, SchurColoring N f → (edits P w f).card ≤ r → ∀ i ∈ P, f i = w i

theorem Locked.radiusBound_one (hP : Locked N P w) : RadiusBound N P w 1 :=
  fun _ hf hcard => hP.agree_of_card_edits_le_one hf hcard

/-- Agreement on pins after a possible global colour renaming. Properness of
the full colouring, when needed, is a separate hypothesis. -/
def RenamedCompletion (P : Finset ℕ) (w f : ℕ → Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i ∈ P, σ (f i) = w i

/-- A proper fixed-length move with at most `r` changed sites after alignment. -/
def RenamedMove (N r : ℕ) (w f : ℕ → Fin n) : Prop :=
  SchurColoring N f ∧ ∃ σ : Equiv.Perm (Fin n),
    (edits (Finset.Icc 1 N) w (σ ∘ f)).card ≤ r

/-- The pin change bound implies the move bound, including moves aligned by a
global permutation of the colours. -/
theorem RadiusBound.renamedMove {r : ℕ} {v : ℕ → Fin n} (h : RadiusBound N P v r)
    (hP : P ⊆ Finset.Icc 1 N) (hw : RenamedCompletion P v w)
    (hmove : RenamedMove N r w f) : RenamedCompletion P v f := by
  obtain ⟨τ, hτ⟩ := hw
  obtain ⟨hf, σ, hσ⟩ := hmove
  refine ⟨σ.trans τ, h (τ ∘ σ ∘ f) ((hf.comp_perm σ).comp_perm τ) ?_⟩
  refine (Finset.card_le_card ?_).trans hσ
  intro i hi
  obtain ⟨hiP, hne⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hP hiP, ?_⟩
  intro heq
  exact hne ((congrArg τ heq).trans (hτ i hiP))

theorem RadiusBound.renamedPath {r : ℕ} {v : ℕ → Fin n} (h : RadiusBound N P v r)
    (hP : P ⊆ Finset.Icc 1 N) (hw : RenamedCompletion P v w)
    (hpath : Relation.ReflTransGen (RenamedMove N r) w f) : RenamedCompletion P v f := by
  induction hpath with
  | refl => exact hw
  | tail _ hmove ih => exact h.renamedMove hP ih hmove

/-- A proper word outside a certified completion set differs in at least `r + 1`
assigned sites after every global renaming. -/
theorem RadiusBound.card_edits_renamed {r : ℕ} (h : RadiusBound N P w r)
    (hf : SchurColoring N f) (hout : ¬ RenamedCompletion P w f)
    (σ : Equiv.Perm (Fin n)) : r + 1 ≤ (edits P w (σ ∘ f)).card := by
  by_contra! hlt
  exact hout ⟨σ, h (σ ∘ f) (hf.comp_perm σ) (by omega)⟩

/-- A sequence of proper one-site moves preserves the greatest locked support,
allowing a global colour renaming at each step. -/
theorem core_renamedPath {v : ℕ → Fin n} (hP : P ⊆ Finset.Icc 1 N)
    (hw : RenamedCompletion P v w) (hpath : Relation.ReflTransGen (RenamedMove N 1) w f) :
    RenamedCompletion (core N P v) v f := by
  obtain ⟨hsub, hlocked, _⟩ := core_spec N P v
  obtain ⟨σ, hσ⟩ := hw
  exact hlocked.radiusBound_one.renamedPath (hsub.trans hP) ⟨σ, fun i hi => hσ i (hsub hi)⟩ hpath

end ClassicalSchur.LockedCore
