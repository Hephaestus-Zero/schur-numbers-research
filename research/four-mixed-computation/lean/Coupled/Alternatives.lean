/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.DuoWord

/-! # A colour used three times or a pair in a short relation -/

namespace ClassicalSchur.Coupled.Ten
open ThreeSplit ThreeSplit.Cycle Growth GreedyEndpoint ObstructionClosure546

variable {w : Nat → Fin 6}

theorem alternatives (hc : Proper w) (len : (mixedLabels w).length = 4) :
    ∃ x ∈ mixedLabels w, ∃ y ∈ mixedLabels w,
      x ≠ 182 ∧ y ≠ 182 ∧ x ≠ y ∧ greedy 546 w x = greedy 546 w y ∧
        (Related x y ∨ ∃ z ∈ mixedLabels w, z ≠ x ∧ z ≠ y ∧ greedy 546 w x = greedy 546 w z) := by
  let L := mixedLabels w
  have q : 182 ∈ L := mem_mixedLabels.mpr ⟨by decide,by decide,
    fun e => hc 182 182 (by decide) (by decide) (by decide) ⟨rfl,e⟩⟩
  have sm (d : Nat) (h : d ∈ L) : 1 ≤ d ∧ d ≤ 272 := by
    have m := mem_mixedLabels.mp h
    exact ⟨m.1,m.2.1⟩
  obtain ⟨x,mx,y,my,nx,ny,ne,same⟩ := off_centre hc len
  have px : Pick x := ⟨(sm _ mx).1,(sm _ mx).2,nx⟩
  have py : Pick y := ⟨(sm _ my).1,(sm _ my).2,ny⟩
  have eq (d : Nat) (m : d ∈ L) (e : colour w x = colour w d) :
      greedy 546 w x = greedy 546 w d :=
    greedy_eq_of_colour_eq hc px.1 (by have := px.2.1; omega) (sm _ m).1
      (by have := (sm _ m).2; omega) e
  refine ⟨x,mx,y,my,nx,ny,ne,eq y my same,?_⟩
  by_cases xq : colour w x = colour w 182
  · exact .inr ⟨182,q,nx.symm,ny.symm,eq _ q xq⟩
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_range' 1)
  let R := ((L.erase 182).erase x).erase y
  have a : x ∈ L.erase 182 := (List.mem_erase_of_ne nx).mpr mx
  have b : y ∈ (L.erase 182).erase x :=
    (List.mem_erase_of_ne ne.symm).mpr ((List.mem_erase_of_ne ny).mpr my)
  have size : R.length = 1 := by
    change L.length = 4 at len
    unfold R
    rw [List.length_erase_of_mem b,List.length_erase_of_mem a,List.length_erase_of_mem q,len]
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp size
  have m : z ∈ R := by simp [hz]
  have m' : z ∈ (L.erase 182).erase x := List.mem_of_mem_erase m
  have m'' : z ∈ L.erase 182 := List.mem_of_mem_erase m'
  have mz := List.mem_of_mem_erase m''
  have nz : z ≠ 182 := fun h => nd.not_mem_erase (a := 182) (h ▸ m'')
  have zx : z ≠ x := fun h => (nd.erase 182).not_mem_erase (a := x) (h ▸ m')
  have zy : z ≠ y := fun h => ((nd.erase 182).erase x).not_mem_erase (a := y)
    (show y ∈ R by rwa [← h])
  by_cases xz : colour w x = colour w z
  · exact .inr ⟨z,mz,zx,zy,eq _ mz xz⟩
  left
  apply repeated_relation hc _ px py ⟨(sm _ mz).1,(sm _ mz).2,nz⟩ ne same xz xq
  intro d md
  by_cases dq : d = 182
  · simp [dq]
  by_cases dx : d = x
  · simp [dx]
  by_cases dy : d = y
  · simp [dy]
  have t : d ∈ R := (List.mem_erase_of_ne dy).mpr ((List.mem_erase_of_ne dx).mpr
    ((List.mem_erase_of_ne dq).mpr md))
  have dz : d = z := by simpa [hz] using t
  simp [dz]

end ClassicalSchur.Coupled.Ten
