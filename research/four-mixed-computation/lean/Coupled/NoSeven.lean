/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Endpoints
import Coupled.Heavy
import Coupled.OffCentre

/-!
# No repeated greedy colour on 78, 156 and 234 with just four mixed labels

Switch the selected endpoint of 234 to 312. If the colour of 182 is
different, the mark 156 is redundant. Otherwise the red link is bipartite,
contrary to the theorem for a colour selected at three mixed labels.
-/

namespace ClassicalSchur.Coupled.Endpoints
open ThreeSplit ThreeSplit.Cycle GreedyEndpoint ObstructionClosure546 Growth

variable {f : Nat → Colour} {w : Nat → Fin 6} {x y z u v : Nat} {r : Fin 6}

def support := [78,156,182,234]

private theorem unique_pair (co : Covers f support) (e : f 78 = f 156)
    (ne : f 78 ≠ f 182) (diff : f 78 ≠ f 234) :
    Covers f [78,182,234] := by
  intro x y z hx hy hz xy yz tr
  have a := co _ _ _ hx hy hz xy yz tr
  have b := co _ _ _ hy hz hx yz (xy.trans yz).symm (by unfold Tri at *; omega)
  have d := co _ _ _ hz hx hy (xy.trans yz).symm xy (by unfold Tri at *; omega)
  simp only [support,List.mem_cons,List.not_mem_nil,or_false] at a b d ⊢
  unfold Tri Label at *
  have right (u : Nat) (hu : f u = f 156) : u ≠ 182 ∧ u ≠ 234 := by
    exact ⟨fun m => ne (e.trans (m ▸ hu : f 182 = f 156).symm),
      fun m => diff (e.trans (m ▸ hu : f 234 = f 156).symm)⟩
  apply Classical.byContradiction
  intro no
  have red : f x = f 156 := by
    have h : x = 156 ∨ y = 156 := by omega
    rcases h with h|h
    · rw [h]
    · rwa [h] at xy
  have := right x red
  have := right y (xy.symm.trans red)
  have := right z (yz.symm.trans (xy.symm.trans red))
  omega

private theorem tied_centre (co : Covers f [78,182,234]) (q : f 182 = f 234)
    (ne : f 78 ≠ f 182) : False := by
  have new : ∀ i j : Colour, ∃ k : Colour, i ≠ k ∧ j ≠ k := by decide +kernel
  obtain ⟨t,a,b⟩ := new (f 182) (f 78)
  let r := perm (f 182) (f 78) t
  let F := fun d => r (f d)
  obtain ⟨(cq : F 182 = 0),(cg : F 78 = 1),_,inj⟩ := good _ _ _ ne.symm a b
  have cz : F 234 = 0 := (congrArg r q.symm).trans cq
  have cv : Covers F [78,182,234] := fun _ _ _ u v w e h g =>
    co _ _ _ u v w (inj _ _ e) (inj _ _ h) g
  have sign : F 52 ≠ 0 ∨ F 130 ≠ 0 := by
    by_cases e : F 52 = 0
    · right
      intro h
      have m := cv 52 130 182 (by unfold Label; decide) (by unfold Label; decide)
        (by unfold Label; decide) (e.trans h.symm) (h.trans cq.symm) (.inl rfl)
      simp at m
    exact .inl e
  have only (u : Nat) (m : u ∈ [78,182,234]) :
      (u = 78 ∧ F u = 1) ∨ ((u = 182 ∨ u = 234) ∧ F u = 0) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> simp_all
  obtain ⟨d,join⟩ := together cv (x := 234) (by unfold Pick; decide) cz (by
    intro u m h; simpa [h] using only _ m) sign
  have green := alone (i := 1) cv (y := 78) (by unfold Pick; decide) (by
    intro u m h; simpa [h] using only _ m)
  have clear (j : Colour) (m : j ≠ 0) (n : j ≠ 1) : Clean (circle F) j := by
    apply Growth.unused cv
    intro u hu h
    rcases only _ hu with w|w
    · exact n (h.symm.trans w.2)
    · exact m (h.symm.trans w.2)
  have dummy : Pin (circle F) 2 1 := by
    refine ⟨by decide,by decide,?_⟩
    intro u v l
    have bad := clear 2 (by decide) (by decide) _ _ l
    simp at bad
  exact Growth.impossible join green dummy (by decide) (by decide)
    (clear 3 (by decide) (by decide)) (clear 4 (by decide) (by decide))

theorem apart (co : Covers f support) (e : f 78 = f 156)
    (ne : f 78 ≠ f 182) (diff : f 78 ≠ f 234) : False := by
  have cv := unique_pair co e ne diff
  obtain ⟨a,ma,b,mb,n,h⟩ := collision_small cv (by decide) (by decide) (by decide)
  have q : f 182 = f 234 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ma mb
    grind
  exact tied_centre cv q ne


def band (t : Nat) := [78,156,182,t]

private theorem cell {t : Nat} (co : Covers f support) (hx : Label x) (hy : Label y)
    (hz : Label z) (tx : f x = f 78) (ty : f y = f 78) (tz : f z = f 78)
    (tr : Tri x y z) (a : f 78 ≠ f 234) (b : f 78 ≠ f 104) (d : f 78 ≠ f 260)
    (last : (t = 26 ∧ f 78 ≠ f 208) ∨ (t = 208 ∧ f 78 ≠ f 26)) :
    x ∈ band t := by
  have one := co _ _ _ hx hy hz (tx.trans ty.symm) (ty.trans tz.symm) tr
  have two := co _ _ _ hx hz hy (tx.trans tz.symm) (tz.trans ty.symm)
    (by unfold Tri at *; omega)
  have no (m : Nat) (h : f m = f 78) : m ≠ 234 := fun e => a (by rw [← e,h])
  have := no _ tx
  have := no _ ty
  have := no _ tz
  have small (v : Nat) (h : f 78 ≠ f v) : x ≠ v := fun e => h (by rw [← e,tx])
  have := small _ b
  have := small _ d
  simp only [support,band,List.mem_cons,List.not_mem_nil,or_false] at one two ⊢
  unfold Tri Label at *
  rcases last with ⟨rfl,h⟩|⟨rfl,h⟩ <;> have := small _ h <;> omega

def signed (t : Nat) := band t ++ (band t).map opposite

def Crosses (t : Nat) (part : List Nat) :=
  ∀ x ∈ signed t, ∀ y ∈ signed t, x ≠ y → fold (gap x y) ∈ band t →
    part.contains x ≠ part.contains y

instance (t : Nat) (part : List Nat) : Decidable (Crosses t part) := by
  unfold Crosses; infer_instance

theorem split26 : Crosses 26 [78,182,390,520] := by decide +kernel
theorem split208 : Crosses 208 [156,182,208,468] := by decide +kernel

private theorem in_signed {t : Nat} (p : pos u) (h : fold u ∈ band t) : u ∈ signed t := by
  have e : u = fold u ∨ u = opposite (fold u) := by
    unfold pos fold MixedPairCore.rep opposite at *
    omega
  rw [signed,List.mem_append]
  rcases e with he|he
  · exact .inl (he.symm ▸ h : u ∈ band t)
  · exact .inr (List.mem_map.mpr ⟨_,h,he.symm⟩)

private theorem parts {t : Nat} {L : List Nat} (co : Covers f support)
    (a : f 78 ≠ f 234) (b : f 78 ≠ f 104) (d : f 78 ≠ f 260)
    (last : (t = 26 ∧ f 78 ≠ f 208) ∨ (t = 208 ∧ f 78 ≠ f 26))
    (side : Crosses t L) : TwoParts (circle f) (f 78) [] := by
  refine ⟨L.contains,?_⟩
  rintro x y ⟨px,py,ne,(u : f (fold x) = f 78),(v : f (fold y) = f 78),
    (e : f (fold (gap x y)) = f 78)⟩
  have valid (z : Nat) (p : pos z) : Label (fold z) := by
    unfold Label pos fold MixedPairCore.rep at *
    omega
  have hx := valid x px
  have hy := valid y py
  have hz := valid _ (gap_pos px.2 py.2 ne)
  have tri : Tri (fold x) (fold y) (fold (gap x y)) := by
    unfold Tri pos fold gap MixedPairCore.rep at *
    omega
  have sx := cell co hx hy hz u v e tri a b d last
  have sy := cell co hy hz hx v e u (by unfold Tri at *; omega) a b d last
  have sz := cell co hz hx hy e u v (by unfold Tri at *; omega) a b d last
  exact .inr (.inr (side _ (in_signed px sx) _ (in_signed py sy) ne sz))

theorem central (co : Covers f support) (e : f 78 = f 156) (centre : f 78 = f 182)
    (a : f 78 ≠ f 234) (b : f 78 ≠ f 104) (d : f 78 ≠ f 260)
    (last : f 78 ≠ f 208 ∨ f 78 ≠ f 26) : False := by
  have no : ¬TwoParts (circle f) (f 78) [] := Three.heavy (t := 234) co
    (List.Subset.refl _) (by unfold Pick; decide) (by unfold Pick; decide)
    (by decide) (by decide) (.inl rfl) e centre
  rcases last with h|h
  · exact no (parts co a b d (.inl ⟨rfl,h⟩) split26)
  · exact no (parts co a b d (.inr ⟨rfl,h⟩) split208)

end ClassicalSchur.Coupled.Endpoints
