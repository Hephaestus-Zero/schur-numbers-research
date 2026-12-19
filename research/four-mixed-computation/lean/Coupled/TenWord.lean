/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.TenFrame
import Coupled.TenCompute
import Coupled.Place

/-! # Three distinct selected colours and four mixed labels -/

namespace ClassicalSchur.Coupled.Ten
open ThreeSplit ThreeSplit.Cycle Growth ObstructionClosure546 GreedyEndpoint
open Eight (otherColour other_ne)

variable {a b x y z : Nat} {w : Nat → Fin 6}

theorem impossible {c : Colouring} {num : Nat → Nat}
    (red : Model c 0 a b num) (one : Pin c 1 z) (ne : z ≠ 182)
    (two : Pin c 2 182) (clean3 : Clean c 3) (clean4 : Clean c 4) : False := by
  let A := otherColour c 0 (gap b a)
  let B := otherColour c 0 (shift (shift a a) b)
  let C := otherColour c 0 (shift a (shift b b))
  let D := otherColour c 0 (triple a)
  let E := otherColour c 0 (triple b)
  let T := otherColour c 1 (triple z)
  have sys : System c (book A B C D E T) := by
    refine ⟨red.sym,?_⟩
    intro i
    by_cases zero : i = 0
    · subst i; exact red.spec
    have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide +kernel
    rcases h with e|e|e|e <;> subst i
    · exact pin_spec red.sym one ne
    · exact centre_spec red.sym two
    · exact clean_spec clean3
    · exact clean_spec clean4
  have gap := Ten.small A B C D E T (other_ne _ _ _) (other_ne _ _ _)
    (other_ne _ _ _) (other_ne _ _ _) (other_ne _ _ _) (other_ne _ _ _)
  exact (by decide : ¬ 546 ≤ 543) (Nat.le_trans sys.full gap)

theorem pick_pos (w : Nat → Fin 6) (hx : Pick x) : pos (chosen w x) := by
  unfold pos chosen MixedPairCore.selected
  unfold Pick at hx
  split <;> omega

theorem coincide (hc : Proper w) (sub : mixedLabels w ⊆ [182,x,y,z])
    (hx : Pick x) (hy : Pick y) (hz : Pick z) (same : colour w x = colour w y)
    (xz : colour w x ≠ colour w z) (xq : colour w x ≠ colour w 182)
    (zq : colour w z ≠ colour w 182) :
    ¬(offsets (chosen w x) (chosen w y)).Nodup := by
  intro nd
  let f := colour w
  let r := perm (f x) (f z) (f 182)
  let F := fun d => r (f d)
  let C := circle F
  obtain ⟨(ax : F x = 0),(az : F z = 1),(aq : F 182 = 2),inj⟩ :=
    good (f x) (f z) (f 182) xz xq zq
  have ay : F y = 0 := (congrArg r same.symm).trans ax
  have co : Covers F (mixedLabels w) := by
    intro u v s hu hv hs uv vs tr
    exact greedy_covers hc (List.Subset.refl _) _ _ _ hu hv hs (inj _ _ uv) (inj _ _ vs) tr
  have only (k d : Nat) (m : d ∈ mixedLabels w) (e : (F d).val = k) :
      ((d = x ∨ d = y) ∧ k = 0) ∨ (d = z ∧ k = 1) ∨ (d = 182 ∧ k = 2) := by
    have g : d = 182 ∨ d = x ∨ d = y ∨ d = z := by simpa using sub m
    rcases g with rfl|rfl|rfl|rfl <;> simp_all
  have acc : Accounts w (f x) [chosen w x,chosen w y] := by
    intro d m ed
    have e : F d = 0 := (congrArg r ed).trans ax
    have h := only 0 d m (by rw [e]; rfl)
    have u : d = x ∨ d = y := by simpa using h
    rcases u with h|h <;> simp [h]
  have red : Model C 0 (chosen w x) (chosen w y) (index (chosen w x) (chosen w y)) := by
    apply regular (circle_sym F) (pick_pos w hx) (pick_pos w hy) nd
    intro u v l
    obtain ⟨pu,pv,ne,cu,cv,ce⟩ := l
    have ln : Link (projected w) (f x) u v :=
      ⟨pu,pv,ne,inj _ _ (cu.trans ax.symm),inj _ _ (cv.trans ax.symm),inj _ _ (ce.trans ax.symm)⟩
    obtain ⟨p,mp,q,mq,_,_,g⟩ := projected_arcs hc acc _ _ ln
    exact ⟨p,mp,q,mq,g⟩
  have centre : Pin C 2 182 := by
    refine ⟨by decide,by decide,?_⟩
    have hit (u : Nat) (m : fold u ∈ mixedLabels w ∧ F (fold u) = 2) :
        u ∈ [182,546-182] := by
      have eq : fold u = 182 := by simpa using only 2 _ m.1 (by rw [m.2]; rfl)
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      unfold fold MixedPairCore.rep at eq
      omega
    exact fun u v l => (touches co l).imp (hit _) (hit _)
  refine impossible red (Growth.alone co hz ?_) hz.2.2 centre (Growth.unused co ?_)
    (Growth.unused co ?_)
  · intro d m e; simpa using only 1 d m (by rw [e]; rfl)
  · intro d m e; simpa using only 3 d m (by rw [e]; rfl)
  · intro d m e; simpa using only 4 d m (by rw [e]; rfl)

end ClassicalSchur.Coupled.Ten
