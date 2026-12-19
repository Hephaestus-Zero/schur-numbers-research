/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitCoverage
import ClassicalSchur.ThreeSplitFrame

/-!
# Directed triangle gaps from an actual word

If three positive gaps sum to 546 and all three sites have the projected
colour, none of their complements can have that colour. If one site fails
to have it, its complement has it, so at least one of the other sites must
also fail. Either way two selected exceptional endpoints agree in direction.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

open ObstructionClosure546 GreedyEndpoint

def projected (w : Nat → Fin 6) (x : Nat) := colour w (MixedPairCore.rep 546 x)
def chosen (w : Nat → Fin 6) (x : Nat) := MixedPairCore.selected (n := 546) w x

variable {w : Nat → Fin 6} {P S : List Nat} {i : Colour} {x y z : Nat}

theorem proj_symm (w : Nat → Fin 6) : Symmetric (projected w) := by
  intro x hx
  unfold projected
  congr 1
  unfold opposite MixedPairCore.rep pos at *
  omega

theorem proj_orbit (hc : Proper w) (hn : (mixedLabels w).length ≤ 3) :
    NoOrbit (projected w) := by
  intro d hd nq nr h0 h1 h2
  let m := MixedPairCore.rep 546 d
  have hm : 1 ≤ m ∧ m ≤ 273 ∧ m ≠ 182 := by
    unfold m MixedPairCore.rep
    unfold pos at hd
    omega
  suffices h : 4 ≤ (mixedLabels w).length by omega
  apply four_le_of_orbit hc hm.1 hm.2.1 hm.2.2 h0
  · by_cases le : d ≤ 273
    · have e : MixedPairCore.rep 546 (m + 182) = MixedPairCore.rep 546 (shift d 182) := by
        unfold m MixedPairCore.rep shift; unfold pos at hd; omega
      rw [e]; exact h1
    · have e : MixedPairCore.rep 546 (m + 182) = MixedPairCore.rep 546 (shift d 364) := by
        unfold m MixedPairCore.rep shift; unfold pos at hd; omega
      rw [e]; exact h2
  · by_cases le : d ≤ 273
    · have e : offset 182 m = MixedPairCore.rep 546 (shift d 364) := by
        unfold m MixedPairCore.rep shift offset; unfold pos at hd; omega
      rw [e]; exact h2
    · have e : offset 182 m = MixedPairCore.rep 546 (shift d 182) := by
        unfold m MixedPairCore.rep shift offset; unfold pos at hd; omega
      rw [e]; exact h1

/-- Every pair of this colour outside the listed directions is matched. -/
def Accounts (w : Nat → Fin 6) (i : Colour) (P : List Nat) : Prop :=
  ∀ d ∈ mixedLabels w, colour w d = i → chosen w d ∈ P

private def Site (w : Nat → Fin 6) (A : Fin 6) (P : List Nat) (x : Nat) : Prop :=
  pos x ∧ (w x = A ∨ w (opposite x) = A) ∧
    (w x ≠ A → opposite x ∈ P) ∧ (w (opposite x) ≠ A → x ∈ P)

private theorem site {A : Fin 6} (hp : Accounts w i P) (hx : pos x)
    (he : projected w x = i) (e : w (chosen w (MixedPairCore.rep 546 x)) = A) :
    Site w A P x := by
  let r := MixedPairCore.rep 546 x
  have rcase : r = x ∨ r = opposite x := by
    unfold r MixedPairCore.rep opposite
    omega
  have ce : chosen w r = x ∨ chosen w r = opposite x := by
    unfold chosen MixedPairCore.selected
    have := hx.2
    unfold opposite at *
    split <;> omega
  have bad (ne : w x ≠ w (opposite x)) : chosen w r ∈ P := by
    apply hp _ _ he
    apply mem_mixedLabels.mpr
    have nd : x ≠ opposite x := fun h => ne (congrArg w h)
    obtain ⟨lx,ux⟩ := hx
    refine ⟨?_,?_,?_⟩
    · unfold MixedPairCore.rep; omega
    · unfold opposite at nd; unfold MixedPairCore.rep; omega
    · change w r ≠ w (546-r)
      rcases rcase with h | h
      · rwa [h]
      · rw [h,show 546 - opposite x = x by unfold opposite; omega]
        exact Ne.symm ne
  change w (chosen w r) = A at e
  unfold Site
  rcases ce with h | h <;> rw [h] at e <;> grind

private def two (P : List Nat) (x y z : Nat) : Prop :=
  (x ∈ P ∧ y ∈ P) ∨ (x ∈ P ∧ z ∈ P) ∨ (y ∈ P ∧ z ∈ P)

private theorem aligned {A : Fin 6} (hc : Proper w)
    (sx : Site w A P x) (sy : Site w A P y) (sz : Site w A P z)
    (sum : x+y+z = 546) :
    two P x y z ∨ two P (opposite x) (opposite y) (opposite z) := by
  have forbid {u v t : Nat} (hu : pos u) (hv : pos v) (h : u+v+t = 546)
      (cu : w u = A) (cv : w v = A) (ct : w (opposite t) = A) : False := by
    apply hc u v hu.1 hv.1 (by omega)
    exact ⟨cu.trans cv.symm,by rw [show u+v = opposite t by unfold opposite; omega,cv,ct]⟩
  have e₁ := forbid sx.1 sy.1 sum
  have e₂ := forbid (t := y) sx.1 sz.1 (by omega)
  have e₃ := forbid (t := x) sy.1 sz.1 (by omega)
  unfold Site at sx sy sz
  unfold two
  grind


private def Generated (c : Colouring) (i : Colour) (P : List Nat) (x y : Nat) :=
  ∃ a ∈ P, ∃ b ∈ P,
    pos (shift a b) ∧ c (shift a b) = i ∧ (Arc x y a b ∨ Arc y x a b)

private theorem arcs_of_order (hc : Proper w) (hp : Accounts w i P)
    (l : Link (projected w) i x y) (lt : x < y) :
    Generated (projected w) i P x y := by
  obtain ⟨px,py,ne,cx,cy,cz⟩ := l
  let z := gap x y
  have pz := gap_pos px.2 py.2 ne
  have sy := proj_symm w
  have ct := (sy y py).trans cy
  let r := MixedPairCore.rep 546 x
  let A := w (chosen w r)
  have agree {d : Nat} (pd : pos d) (ed : projected w d = i) :
      Site w A P d := by
    apply site hp pd ed
    unfold A chosen r
    rw [selected_eq_greedy w 546,selected_eq_greedy w 546]
    exact greedy_eq_of_colour_eq hc (MixedPairCore.rep_bounds pd.1 pd.2).1
      (MixedPairCore.rep_bounds pd.1 pd.2).2 (MixedPairCore.rep_bounds px.1 px.2).1
      (MixedPairCore.rep_bounds px.1 px.2).2 (ed.trans cx.symm)
  have sum : x + z + opposite y = 546 := by
    unfold z gap opposite
    unfold pos at px py
    omega
  have h := aligned hc (agree px cx) (agree pz cz) (agree py.opp ct) sum
  rw [opp_opp py] at h
  change pos z at pz
  change projected w z = i at cz
  refine (show two P x z (opposite y) ∨ two P (opposite x) (opposite z) y from h).elim ?_ ?_
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩)
    · have e := shift_gap px.2 py.2
      exact ⟨x,ha,z,hb,by rw [show shift x z = y from e]; exact py,
        by rw [show shift x z = y from e]; exact cy,.inl (.inr (.inl ⟨rfl,e.symm⟩))⟩
    · have e : shift x (opposite y) = opposite z := by
        unfold shift opposite pos at *
        omega
      exact ⟨x,ha,opposite y,hb,by rw [e]; exact pz.opp,by rw [e,sy _ pz,cz],
        .inl (.inl ⟨rfl,(opp_opp py).symm⟩)⟩
    · have e : shift (opposite y) z = opposite x := by
        unfold shift opposite pos at *
        omega
      exact ⟨opposite y,hb,z,ha,by rw [e]; exact px.opp,by rw [e,sy _ px,cx],
        .inr (.inr (.inr ⟨(opp_opp py).symm,by rw [e,opp_opp px]⟩))⟩
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩)
    · have e : shift (opposite x) (opposite z) = opposite y := by
        unfold shift opposite pos at *
        omega
      exact ⟨opposite x,ha,opposite z,hb,by rw [e]; exact py.opp,by rw [e,ct],
        .inl (.inr (.inr ⟨(opp_opp px).symm,by rw [e,opp_opp py]⟩))⟩
    · have e : shift y (opposite x) = z := by
        unfold shift opposite pos at *
        omega
      exact ⟨y,hb,opposite x,ha,by rw [e]; exact pz,by rw [e,cz],
        .inr (.inl ⟨rfl,(opp_opp px).symm⟩)⟩
    · have e : shift y (opposite z) = x := by
        unfold shift opposite pos at *
        omega
      exact ⟨y,hb,opposite z,ha,by rw [e]; exact px,by rw [e,cx],
        .inr (.inr (.inl ⟨rfl,e.symm⟩))⟩

theorem projected_arcs (hc : Proper w) (hp : Accounts w i P) :
    ∀ x y, Link (projected w) i x y → ∃ a ∈ P, ∃ b ∈ P, pos (shift a b) ∧
      projected w (shift a b) = i ∧ (Arc x y a b ∨ Arc y x a b) := by
  intro x y l
  by_cases h : x < y
  · exact arcs_of_order hc hp l h
  obtain ⟨px,py,ne,cx,cy,cz⟩ := l
  have rev : gap y x = opposite (gap x y) := by
    unfold gap opposite pos at *
    omega
  have l' : Link (projected w) i y x :=
    ⟨py,px,ne.symm,cy,cx,by rw [rev,proj_symm w _ (gap_pos px.2 py.2 ne),cz]⟩
  obtain ⟨a,ha,b,hb,p,e,arc⟩ := arcs_of_order hc hp l' (by omega)
  exact ⟨a,ha,b,hb,p,e,arc.symm⟩

theorem projected_frame (hc : Proper w) (hn : (mixedLabels w).length ≤ 3)
    (hp : Accounts w i P) (live : ∀ a ∈ P, pos a ∧ projected w a = i)
    (dist : (signed P).Nodup) : Frame (projected w) i P :=
  ⟨proj_symm w,proj_orbit hc hn,live,dist,projected_arcs hc hp⟩

end ClassicalSchur.ThreeSplit.Cycle
