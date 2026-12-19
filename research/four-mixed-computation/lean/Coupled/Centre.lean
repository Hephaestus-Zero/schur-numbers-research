/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Ten
import Coupled.Specs

/-! # A single step of order three -/

namespace ClassicalSchur.Coupled.Ten
open ThreeSplit.Cycle Growth
variable {c : Colouring} {i : Colour}

theorem centre_spec (s : Symmetric c) (p : Pin c i 182) : Has c i centre := by
  have cut : Cover c i [182] := by
    intro u v l
    have h := p.path s l
    have ne := l.2.2.1
    simp only [Path,Near,List.mem_singleton] at *
    omega
  have low (A X) (cl : Clique c A X) : Disjoint c i X := by
    apply p.inactive s cl
    simp [target]
  constructor
  · exact p.mono
  · intro h; contradiction
  · intro j clean X cl
    apply six s (low _ _ cl) _ cl
    exact (clean_spec clean).silent _ _ cl rfl
  · exact fun _ _ cl _ => low _ _ cl
  · exact fun _ _ _ _ _ cl hh rest b => (covered_degree cl hh cut rest b).1
  · intro A X B n cl rest b _ all
    have h := card_step (d := 182) cl.nd cl.small (fun h hh =>
      (covered_degree cl hh cut rest b).2 (all _ hh) _ (by simp))
    change (X.length % 3 == 0) = true
    rw [beq_iff_eq]
    omega

end ClassicalSchur.Coupled.Ten
