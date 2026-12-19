/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.ScoreCheck
import Coupled.TenLabel

/-! # Two repeated colours, one of them containing the central step -/

namespace ClassicalSchur.Coupled.Ten
open ThreeSplit ThreeSplit.Cycle Growth GreedyEndpoint ObstructionClosure546
open Eight (other_ne Joined signals)

variable {c : Colouring} {a b k x y z : Nat} {w : Nat → Fin 6}

theorem pair_impossible {num : Nat → Nat}
    (p : Model c 0 a b num) (q : Joined c 1 k)
    (c2 : Clean c 2) (c3 : Clean c 3) (c4 : Clean c 4) : False := by
  let r := bookRow c 0 a b
  let s := joint (signals c 1 k)
  have h : System c (Score.duo r s) := by
    refine ⟨p.sym,?_⟩
    intro i
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide +kernel
    rcases e with e|e|e|e|e <;> subst i
    · exact p.spec
    · exact joined_spec q
    · exact clean_spec c2
    · exact clean_spec c3
    · exact clean_spec c4
  have m : Score.score 0 r ≤ 273 :=
    Score.ten _ _ _ _ _ (other_ne _ _ _) (other_ne _ _ _) (other_ne _ _ _)
      (other_ne _ _ _) (other_ne _ _ _)
  have n : Score.score 1 s ≤ 255 :=
    Score.eight _ _ _ (other_ne _ _ _) (other_ne _ _ _) (other_ne _ _ _)
  have := Nat.le_trans h.full (Score.split r s)
  omega

private theorem third : ∀ u v : Colour, ∃ t : Colour, u ≠ t ∧ v ≠ t := by decide +kernel

theorem pair_coincide (hc : Proper w) (sub : mixedLabels w ⊆ [182,x,y,z])
    (hx : Pick x) (hy : Pick y) (hz : Pick z) (same : colour w x = colour w y)
    (xq : colour w x ≠ colour w 182) (zq : colour w z = colour w 182) :
    ¬(offsets (chosen w x) (chosen w y)).Nodup := by
  intro nd
  let f := colour w
  obtain ⟨t,u,v⟩ := third (f x) (f 182)
  let r := perm (f x) (f 182) t
  let F := fun d => r (f d)
  let C := circle F
  obtain ⟨(ax : F x = 0),(aq : F 182 = 1),_,inj⟩ := good (f x) (f 182) t xq u v
  have ay : F y = 0 := (congrArg r same.symm).trans ax
  have az : F z = 1 := (congrArg r zq).trans aq
  have co : Covers F (mixedLabels w) := by
    intro u v s hu hv hs uv vs tr
    exact greedy_covers hc (List.Subset.refl _) _ _ _ hu hv hs (inj _ _ uv) (inj _ _ vs) tr
  have only (k d : Nat) (m : d ∈ mixedLabels w) (e : (F d).val = k) :
      ((d = x ∨ d = y) ∧ k = 0) ∨ ((d = 182 ∨ d = z) ∧ k = 1) := by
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
  have blue (d : Nat) (m : d ∈ mixedLabels w) (e : F d = 1) : d = 182 ∨ d = z := by
    simpa using only 1 d m (by rw [e]; rfl)
  have sign := sign_greedy hc hz zq (fun d m h => blue _ m ((congrArg r h).trans aq))
  obtain ⟨k,q⟩ := Growth.together co hz az blue
    (sign.imp (fun h e => h (inj _ _ (e.trans aq.symm)))
      (fun h e => h (inj _ _ (e.trans aq.symm))))
  refine pair_impossible red q (Growth.unused co ?_) (Growth.unused co ?_) (Growth.unused co ?_)
  · intro d m e; simpa using only 2 d m (by rw [e]; rfl)
  · intro d m e; simpa using only 3 d m (by rw [e]; rfl)
  · intro d m e; simpa using only 4 d m (by rw [e]; rfl)

theorem repeated_relation (hc : Proper w) (sub : mixedLabels w ⊆ [182,x,y,z])
    (hx : Pick x) (hy : Pick y) (hz : Pick z) (ne : x ≠ y)
    (same : colour w x = colour w y) (xz : colour w x ≠ colour w z)
    (xq : colour w x ≠ colour w 182) : Related x y := by
  apply relation (w := w) hx hy ne
  by_cases zq : colour w z = colour w 182
  · exact pair_coincide hc sub hx hy hz same xq zq
  · exact coincide hc sub hx hy hz same xz xq zq

end ClassicalSchur.Coupled.Ten
