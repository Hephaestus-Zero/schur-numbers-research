/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Place
import Coupled.Compute

/-!
# Two of the three noncentral split labels repeat a colour

Select the lower endpoint unless it has the colour of 546. In any
proper word with exactly four mixed pairs, two of the three mixed
labels different from 182 must have the same selected colour.
-/

namespace ClassicalSchur.Coupled.Growth
open ThreeSplit ThreeSplit.Cycle Eight GreedyEndpoint ObstructionClosure546

variable {S : List Nat} {f : Nat → Colour} {x y z : Nat} {w : Nat → Fin 6}

theorem impossible {c : Colouring} {k : Nat}
    (red : Joined c 0 k) (one : Pin c 1 y) (two : Pin c 2 z)
    (ny : y ≠ 182) (nz : z ≠ 182)
    (clean3 : Clean c 3) (clean4 : Clean c 4) : False := by
  let t := signals c 0 k
  let u := otherColour c 1 (triple y)
  let v := otherColour c 2 (triple z)
  have sys : System c (pattern t.a t.b t.g u v) := by
    refine ⟨red.sym,?_⟩
    intro i
    by_cases zero : i = 0
    · subst i; exact joined_spec red
    have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide +kernel
    rcases h with e|e|e|e <;> subst i
    · exact pin_spec red.sym one ny
    · exact pin_spec red.sym two nz
    · exact clean_spec clean3
    · exact clean_spec clean4
  have gap := small t.a t.b t.g u v (other_ne _ _ _) (other_ne _ _ _)
    (other_ne _ _ _) (other_ne _ _ _) (other_ne _ _ _)
  exact (by decide : ¬ 546 ≤ 542) (Nat.le_trans sys.full gap)

private theorem named (co : Covers f S) (sub : S ⊆ [182,x,y,z])
    (hx : Pick x) (hy : Pick y) (hz : Pick z)
    (q : f 182 = 0) (a : f x = 0) (b : f y = 1) (g : f z = 2)
    (sign : f (offset 182 x) ≠ 0 ∨ f (MixedPairCore.rep 546 (x+182)) ≠ 0) : False := by
  have cases (d : Nat) (m : d ∈ S) : d = 182 ∨ d = x ∨ d = y ∨ d = z := by simpa using sub m
  have only (i d : Nat) (m : d ∈ S) (e : (f d).val = i) :
      ((d = 182 ∨ d = x) ∧ i = 0) ∨ (d = y ∧ i = 1) ∨ (d = z ∧ i = 2) := by
    rcases cases d m with rfl|rfl|rfl|rfl <;> simp_all
  obtain ⟨k,p⟩ := together co hx a (fun d h e => by
    have u := only 0 d h (by rw [e]; rfl)
    simpa using u) sign
  refine impossible p (alone co hy ?_) (alone co hz ?_) hy.2.2 hz.2.2
    (unused co ?_) (unused co ?_)
  · intro d m e; simpa using only 1 d m (by rw [e]; rfl)
  · intro d m e; simpa using only 2 d m (by rw [e]; rfl)
  · intro d m e; simpa using only 3 d m (by rw [e]; rfl)
  · intro d m e; simpa using only 4 d m (by rw [e]; rfl)

theorem tied (hc : Proper w) (sub : mixedLabels w ⊆ [182,x,y,z])
    (hx : Pick x) (hy : Pick y) (hz : Pick z)
    (same : colour w x = colour w 182)
    (xy : colour w x ≠ colour w y) (xz : colour w x ≠ colour w z)
    (yz : colour w y ≠ colour w z) : False := by
  let f := colour w
  let r := perm (f x) (f y) (f z)
  obtain ⟨a,b,g,inj⟩ := good (f x) (f y) (f z) xy xz yz
  have first : r (f 182) = 0 := by rw [show f 182 = f x from same.symm]; exact a
  have co : Covers (fun d => r (f d)) (mixedLabels w) := by
    intro u v s hu hv hs uv vs tr
    exact greedy_covers hc (List.Subset.refl _) _ _ _ hu hv hs (inj _ _ uv) (inj _ _ vs) tr
  have sign := sign_greedy hc hx same (fun d m h => by
    have choices := sub m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
    rcases choices with e|e|rfl|rfl
    · exact .inl e
    · exact .inr e
    · exact False.elim (xy (same.trans h.symm))
    · exact False.elim (xz (same.trans h.symm)))
  exact named co sub hx hy hz first a b g
    (sign.imp (fun h e => h (inj _ _ (e.trans first.symm)))
      (fun h e => h (inj _ _ (e.trans first.symm))))

theorem off_centre (hc : Proper w) (len : (mixedLabels w).length = 4) :
    ∃ a ∈ mixedLabels w, ∃ b ∈ mixedLabels w, a ≠ 182 ∧ b ≠ 182 ∧
      a ≠ b ∧ colour w a = colour w b := by
  let L := mixedLabels w
  have q : 182 ∈ L := mem_mixedLabels.mpr ⟨by decide,by decide,
    fun e => hc 182 182 (by decide) (by decide) (by decide) ⟨rfl,e⟩⟩
  have sm (d : Nat) (h : d ∈ L) : 1 ≤ d ∧ d ≤ 272 := by
    have a := mem_mixedLabels.mp h
    exact ⟨a.1,a.2.1⟩
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_range' 1)
  apply Classical.byContradiction
  intro no
  obtain ⟨x,mx,nx,same⟩ : ∃ x ∈ L, x ≠ 182 ∧ colour w x = colour w 182 := by
    obtain ⟨a,ha,b,hb,ne,eq⟩ := collision (greedy_covers hc (List.Subset.refl _)) sm q len
    by_cases h : a = 182
    · subst a; exact ⟨_,hb,ne.symm,eq.symm⟩
    by_cases g : b = 182
    · subst b; exact ⟨_,ha,h,eq⟩
    exact False.elim (no ⟨_,ha,_,hb,h,g,ne,eq⟩)
  let R := (L.erase 182).erase x
  have mx' := (List.mem_erase_of_ne nx).mpr mx
  have two : R.length = 2 := by
    change L.length = 4 at len
    rw [show R = (L.erase 182).erase x from rfl,List.length_erase_of_mem mx',
      List.length_erase_of_mem q,len]
  have names : ∃ y z, R = [y,z] := by
    match R with
    | [y,z] => exact ⟨_,_,rfl⟩
    | [] | [_] | _::_::_::_ => simp at two
  obtain ⟨y,z,r⟩ := names
  have rest (d : Nat) (h : d ∈ R) : d ∈ L ∧ Pick d ∧ d ≠ x := by
    have mem : d ∈ L.erase 182 := List.mem_of_mem_erase h
    have m := List.mem_of_mem_erase mem
    exact ⟨m,⟨(sm _ m).1,(sm _ m).2,fun e => nd.not_mem_erase (a := 182) (e ▸ mem)⟩,
      fun e => (nd.erase 182).not_mem_erase (a := x) (show x ∈ R by rwa [← e])⟩
  obtain ⟨my,hy,dy⟩ := rest y (by rw [r]; simp)
  obtain ⟨mz,hz,dz⟩ := rest z (by rw [r]; simp)
  have yz : y ≠ z := by
    have u : R.Nodup := (nd.erase 182).erase x
    simpa [r] using u
  apply tied hc (x := x) (y := y) (z := z) _ ⟨(sm _ mx).1,(sm _ mx).2,nx⟩ hy hz same
    (fun e => no ⟨_,mx,_,my,nx,hy.2.2,dy.symm,e⟩)
    (fun e => no ⟨_,mx,_,mz,nx,hz.2.2,dz.symm,e⟩)
    (fun e => no ⟨_,my,_,mz,hy.2.2,hz.2.2,yz,e⟩)
  intro d md
  by_cases h : d = 182
  · simp [h]
  by_cases g : d = x
  · simp [g]
  have t : d ∈ R := (List.mem_erase_of_ne g).mpr ((List.mem_erase_of_ne h).mpr md)
  rw [r] at t
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t)

/-- State the conclusion using the original six colours. -/
theorem off_centre_greedy (hc : Proper w) (len : (mixedLabels w).length = 4) :
    ∃ a ∈ mixedLabels w, ∃ b ∈ mixedLabels w, a ≠ 182 ∧ b ≠ 182 ∧
      a ≠ b ∧ greedy 546 w a = greedy 546 w b := by
  obtain ⟨a,ha,b,hb,na,nb,ne,e⟩ := off_centre hc len
  have ma := mem_mixedLabels.mp ha
  have mb := mem_mixedLabels.mp hb
  exact ⟨_,ha,_,hb,na,nb,ne,greedy_eq_of_colour_eq hc ma.1 (by omega) mb.1 (by omega) e⟩

end ClassicalSchur.Coupled.Growth
