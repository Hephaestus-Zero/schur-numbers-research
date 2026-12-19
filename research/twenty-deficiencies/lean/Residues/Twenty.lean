/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Outside
import Residues.Rules

/-! # What remains to certify the bound of twenty
Both finite premises are explicit. Neither is supplied by a Lean axiom.
-/

namespace ClassicalSchur.Residues
open scoped Classical
noncomputable section

/-- A check on sign lists only, with the self-opposite residue excluded.
The pair and triple bounds in Geometry apply to arbitrary difference sets. -/
def BalancedCheck : Prop :=
  ∀ L M K : List Nat, L.Nodup → M.Nodup → K.Nodup →
    short L → short M → short K →
    23 ≤ M.length → K.length ≤ M.length → M.length ≤ L.length →
    L.length + M.length + K.length = 71 →
    evenSite (signed L) → evenSite (signed M) →
    ¬Geometry (signed L) (signed M) (signed K)

theorem finish (small : CoverCheck) (balanced : BalancedCheck)
    {A B C : Family} (g : Geometry A B C) : False := by
  obtain ⟨X,Y,Z,h,zy,yx⟩ := g.sorted
  by_cases e : size Y ≤ 44
  · exact small_second small h e (by omega)
  obtain ⟨L,l,sl,lx,sx⟩ := sign_count h.aa
  obtain ⟨M,m,sm,my,sy⟩ := sign_count h.bb
  obtain ⟨K,k,sk,kz,sz⟩ := sign_count h.cc
  have total := h.covered
  subst X Y Z
  exact balanced L M K l m k sl sm sk (by omega) (by omega) (by omega) (by omega)
    (h.has_even (by omega)) (h.turn.has_even (by omega)) h

theorem twenty_of_checks (small : CoverCheck) (balanced : BalancedCheck)
    {w : Word} (pr : Proper 546 w) (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    20 ≤ (noncentral w).length := by
  apply Classical.byContradiction
  intro few
  obtain ⟨_,_,_,g⟩ := trim pr ha hb (by omega)
  exact finish small balanced g

end
end ClassicalSchur.Residues
