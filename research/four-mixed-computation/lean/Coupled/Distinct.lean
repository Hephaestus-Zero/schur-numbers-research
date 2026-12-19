/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Budget
import ClassicalSchur.ThreeSplitCore

/-!
# Four mixed pairs cannot all choose distinct colours

The endpoint chosen from each pair can be arbitrary as long as its
colour differs from that of position 546. The numerical argument uses
no five-colour Schur bound and no external Ramsey number.
-/

namespace ClassicalSchur.Coupled
open ThreeSplit ThreeSplit.Cycle ObstructionClosure546

variable {c : Colouring} {S : List Nat} {i : Colour} {f : Nat → Colour}
    {x y : Nat}

def fold (x : Nat) := MixedPairCore.rep 546 x

def circle (f : Nat → Colour) (d : Nat) := f (fold d)

theorem circle_sym (f : Nat → Colour) : Symmetric (circle f) := by
  intro d hd
  unfold circle
  congr 1
  unfold fold MixedPairCore.rep pos opposite at *
  omega

private theorem fold_label (px : pos x) : Label (fold x) := by
  unfold pos Label fold MixedPairCore.rep at *
  omega

theorem touches (co : Covers f S) (l : Link (circle f) i x y) :
    (fold x ∈ S ∧ f (fold x) = i) ∨ (fold y ∈ S ∧ f (fold y) = i) := by
  obtain ⟨px,py,ne,cx,cy,e⟩ := l
  have tr : Tri (fold x) (fold y) (fold (gap x y)) := by
    unfold pos Tri fold MixedPairCore.rep gap at *
    omega
  have h := co _ _ _ (fold_label px) (fold_label py) (fold_label (gap_pos px.2 py.2 ne))
    (cx.trans cy.symm) (cy.trans e.symm) tr
  exact h.imp (fun u => ⟨u,cx⟩) (fun v => ⟨v,cy⟩)

private theorem count_hits (L : List Colour) :
    total (List.finRange 5) (fun i => if i ∈ L then 1 else 0) ≤ L.length := by
  induction L with
  | nil => simp [total,List.map_const']
  | cons a L ih =>
    let A := List.finRange 5
    have eq : total A (fun i => if i = a then 1 else 0) = 1 := by
      rw [total.remove (show a ∈ A from List.mem_finRange _),ite_eq_left rfl]
      rw [total.congr (g := fun _ => 0) (by
        intro i h
        have ne : i ≠ a := fun e => (List.nodup_finRange _).not_mem_erase (a := a) (e ▸ h)
        simp [ne])]
      simp [total.fixed]
    have le (B : List Colour) : total B (fun i => if i ∈ a::L then 1 else 0) ≤
        total B (fun i => if i = a then 1 else 0) + total B (fun i => if i ∈ L then 1 else 0) := by
      induction B with
      | nil => exact Nat.le_refl _
      | cons i B h =>
        simp only [total,List.map_cons,List.sum_cons,List.mem_cons] at h ⊢
        by_cases e : i = a
        · simp only [e,true_or,ite_true]
          omega
        · simp [e]
          omega
    exact Nat.le_trans (le A) (by rw [eq,List.length_cons,Nat.add_comm]; exact Nat.add_le_add_right ih 1)

private theorem evaluate {w : Colour → Nat} (L : List Colour)
    (unit : ∀ i, w i ≤ 1) (marked : ∀ i, w i ≠ 0 → i ∈ L) :
    total (List.finRange 5) w ≤ L.length := by
  suffices ∀ B, total B w ≤ total B (fun i => if i ∈ L then 1 else 0) from
    Nat.le_trans (this _) (count_hits L)
  intro B
  induction B with
  | nil => exact Nat.le_refl _
  | cons i B ih =>
    apply Nat.add_le_add _ ih
    change w i ≤ if i ∈ L then 1 else 0
    by_cases h : w i = 0
    · rw [h]; exact Nat.zero_le _
    · rw [ite_eq_left (marked i h)]
      exact unit i

theorem get_plan (co : Covers f S)
    (small : ∀ d ∈ S, 1 ≤ d ∧ d ≤ 272)
    (unique : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    ∃ p, Valid (circle f) p ∧ p.marks (List.finRange 5) ≤ S.length ∧
      p.arrows (List.finRange 5) ≤ (S.erase 182).length := by
  classical
  let pick := fun i => ∃ d ∈ S, f d = i
  let site := fun i => if h : pick i then Classical.choose h else 0
  let p : Plan := ⟨fun i => if pick i then 1 else 0,
    fun i => if pick i then target (circle f) i (site i) else i⟩
  have yes (i : Colour) (h : pick i) : site i ∈ S ∧ f (site i) = i := by
    simp only [site,dite_eq_left h]
    exact Classical.choose_spec h
  have v : Valid (circle f) p := by
    refine ⟨circle_sym f,?_⟩
    intro i
    by_cases h : pick i
    · obtain ⟨mem,col⟩ := yes i h
      have eq (a : Nat) (m : fold a ∈ S ∧ f (fold a) = i) :
          a ∈ [site i,546-site i] := by
        have he := unique _ m.1 _ mem (m.2.trans col.symm)
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        unfold fold MixedPairCore.rep at he
        have := (small _ mem).1
        omega
      refine .inr ⟨by simp [p,h],site i,?_,by simp [p,h]⟩
      exact ⟨(small _ mem).1,(small _ mem).2,fun x y l => (touches co l).imp (eq _) (eq _)⟩
    · refine .inl ⟨by simp [p,h],by simp [p,h],?_⟩
      intro x y l
      rcases touches co l with m|m <;> exact False.elim (h ⟨_,m⟩)
  refine ⟨p,v,?_,?_⟩
  · have le := evaluate (w := p.fee) (S.map f) (fun i => by simp [p]; split <;> decide)
      (by
        intro i ne
        have h : pick i := Classical.byContradiction (fun h => ne (by simp [p,h]))
        exact List.mem_map.mpr ⟨_,yes _ h⟩)
    rwa [List.length_map] at le
  have le := evaluate (w := p.on (List.finRange 5)) ((S.erase 182).map f)
    (fun i => by unfold Plan.on; split <;> decide) (by
      intro i ne
      have h : pick i := Classical.byContradiction (fun h => ne (by simp [Plan.on,p,h]))
      obtain ⟨mem,col⟩ := yes i h
      have diff : site i ≠ 182 := fun eq => ne (by simp [Plan.on,p,h,target,eq])
      exact List.mem_map.mpr ⟨_,(List.mem_erase_of_ne diff).mpr mem,col⟩)
  rwa [List.length_map] at le

theorem collision_small (co : Covers f S)
    (small : ∀ d ∈ S, 1 ≤ d ∧ d ≤ 272) (q : 182 ∈ S) (len : S.length ≤ 4) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ f a = f b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,ok,mb,ma⟩ := get_plan co small (fun a ha b hb e =>
    Classical.byContradiction (fun ne => no ⟨_,ha,_,hb,ne,e⟩))
  rw [List.length_erase_of_mem q] at ma
  have cap : 546 ≤ 538 := Nat.le_trans ok.total (by omega)
  exact (by decide : ¬546 ≤ 538) cap

theorem collision (co : Covers f S)
    (small : ∀ d ∈ S, 1 ≤ d ∧ d ≤ 272) (q : 182 ∈ S) (len : S.length = 4) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ f a = f b :=
  collision_small co small q (Nat.le_of_eq len)

theorem selection_of_collision {w g : Nat → Fin 6} (hc : Proper w)
    (avail : ∀ x, Label x → MixedPairCore.Available 546 w x (g x))
    (force : ∀ f : Nat → Colour, Covers f (mixedLabels w) → (∀ d ∈ mixedLabels w, 1 ≤ d ∧ d ≤ 272) →
      182 ∈ mixedLabels w → ∃ a ∈ mixedLabels w, ∃ b ∈ mixedLabels w, a ≠ b ∧ f a = f b) :
    ∃ a ∈ mixedLabels w, ∃ b ∈ mixedLabels w, a ≠ b ∧ g a = g b := by
  let f := fun x => ColourPresence.encode (w 546) (g x)
  have same (a : Nat) (ha : Label a) (b : Nat) (hb : Label b) (e : f a = f b) : g a = g b :=
    ColourPresence.encode_injective (avail _ ha).1 (avail _ hb).1 e
  have co : Covers f (mixedLabels w) := by
    intro x y z hx hy hz xy yz tr
    exact covers_of_available hc avail (List.Subset.refl _)
      _ _ _ hx hy hz (same _ hx _ hy xy) (same _ hy _ hz yz) tr
  have q : 182 ∈ mixedLabels w :=
    mem_mixedLabels.mpr ⟨by decide,by decide,
      fun e => hc 182 182 (by decide) (by decide) (by decide) ⟨rfl,e⟩⟩
  have sm (d : Nat) (h : d ∈ mixedLabels w) : 1 ≤ d ∧ d ≤ 272 := by
    have a := mem_mixedLabels.mp h
    exact ⟨a.1,a.2.1⟩
  obtain ⟨a,ha,b,hb,ne,eq⟩ := force f co sm q
  exact ⟨_,ha,_,hb,ne,same _ (by unfold Label; have := sm _ ha; omega)
    _ (by unfold Label; have := sm _ hb; omega) eq⟩

/-- Even if both endpoints of a mixed pair avoid the terminal colour
one may choose either. No choice can give four distinct colours. -/
theorem repeated_selection {w g : Nat → Fin 6} (hc : Proper w)
    (len : (mixedLabels w).length = 4)
    (avail : ∀ x, Label x → MixedPairCore.Available 546 w x (g x)) :
    ∃ a ∈ mixedLabels w, ∃ b ∈ mixedLabels w, a ≠ b ∧ g a = g b := by
  exact selection_of_collision hc avail (fun _ co sm q => collision co sm q len)

end ClassicalSchur.Coupled
