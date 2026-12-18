/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Threshold162Selection

/-! Sound terminal-box and single-flip tests for padded supports. -/

namespace ClassicalSchur.Threshold162

open MixedPairCore Reflection546

abbrev TerminalBox := Fin 5 → Option Bool

def flip (e : Choice) (j : Fin 5) : Choice :=
  fun i => if i = j then !e i else e i

def terminalSites (D : Support) (box : TerminalBox) : List Nat :=
  546 :: (List.finRange 5).filterMap fun j =>
    (box j).map fun side => endpoint D (fun _ => side) j

def forcedSites (D : Support) (pass : Choice → Bool) (e : Choice) : List Nat :=
  546 :: (List.finRange 5).filterMap fun j =>
    if pass (flip e j) then none else some (endpoint D (flip e j) j)

def BoxAllows (box : TerminalBox) (e : Choice) : Prop :=
  ∀ j, box j ≠ some (e j)

def boxAllows (box : TerminalBox) (e : Choice) : Bool :=
  (List.finRange 5).all fun j => decide (box j ≠ some (e j))

theorem boxAllows_eq_true {box : TerminalBox} {e : Choice} :
    boxAllows box e = true ↔ BoxAllows box e := by
  simp [boxAllows, BoxAllows, List.all_eq_true, List.mem_finRange]

def assignments (alphabet : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => alphabet.flatMap fun x => (assignments alphabet n).map (Fin.cases x)

theorem mem_assignments {alphabet : List α} {n : Nat} (f : Fin n → α)
    (hf : ∀ i, f i ∈ alphabet) : f ∈ assignments alphabet n := by
  induction n with
  | zero =>
    simp only [assignments, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let tail : Fin n → α := fun i => f i.succ
    refine List.mem_flatMap.mpr ⟨f 0, hf 0, List.mem_map.mpr
      ⟨tail, ih tail (fun i => hf i.succ), ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

def choices : List Choice := assignments [false,true] 5

def terminalBoxes : List TerminalBox := assignments [none,some false,some true] 5

theorem choice_mem (e : Choice) : e ∈ choices := by
  apply mem_assignments
  intro j
  cases e j <;> simp

theorem terminalBox_mem (box : TerminalBox) : box ∈ terminalBoxes := by
  apply mem_assignments
  intro j
  cases box j with
  | none => simp
  | some side => cases side <;> simp

theorem choices_length : choices.length = 32 := by decide

set_option maxRecDepth 4096 in
theorem terminalBoxes_length : terminalBoxes.length = 243 := by decide

def boxPasses (D : Support) (pass : Choice → Bool) (box : TerminalBox) : Bool :=
  !containsSum (terminalSites D box) &&
    choices.all (fun e => !boxAllows box e || pass e)

def terminalBox (c : Nat → Fin 6) (D : Support) : TerminalBox :=
  fun j => if c (D j) = c 546 then some false
           else if c (546-D j) = c 546 then some true else none

theorem boxAllows_terminalBox {c : Nat → Fin 6} {D : Support} (hc : Proper 546 c)
    (hD : ValidSupport D) {e : Choice} :
    BoxAllows (terminalBox c D) e ↔ Admissible c D e := by
  have noBoth (j : Fin 5) (hl : c (D j) = c 546) (hh : c (546-D j) = c 546) : False := by
    have := hD.2 j
    exact hc (D j) (546-D j) (by omega) (by omega) (by omega)
      ⟨hl.trans hh.symm,by rwa [show D j+(546-D j)=546 by omega]⟩
  unfold BoxAllows Admissible
  apply forall_congr'
  intro j
  by_cases hl : c (D j) = c 546 <;> by_cases hh : c (546-D j) = c 546
  · exact (noBoth j hl hh).elim
  all_goals
    cases hej : e j <;> simp [terminalBox,endpoint,hl,hh,hej]

theorem terminalSites_valid {c : Nat → Fin 6} {D : Support} (hc : Proper 546 c)
    (hD : ValidSupport D) : containsSum (terminalSites D (terminalBox c D)) = false := by
  apply containsSum_eq_false_of_mono hc (C := c 546)
  intro x hx
  simp only [terminalSites, List.mem_cons, List.mem_filterMap] at hx
  rcases hx with rfl | ⟨j,_,hj⟩
  · exact ⟨by decide,by decide,rfl⟩
  · have := hD.2 j
    by_cases hl : c (D j) = c 546
    · simp [terminalBox,hl,endpoint] at hj
      exact ⟨by omega,by omega,by simpa [← hj] using hl⟩
    · by_cases hh : c (546-D j) = c 546
      · simp [terminalBox,hl,hh,endpoint] at hj
        exact ⟨by omega,by omega,by simpa [← hj] using hh⟩
      · simp [terminalBox,hl,hh] at hj

theorem terminalBox_passes {c : Nat → Fin 6} {D : Support} (hc : Proper 546 c)
    (hD : ValidSupport D) {pass : Choice → Bool} (hpass : ∀ e, Admissible c D e → pass e = true) :
    boxPasses D pass (terminalBox c D) = true := by
  simp only [boxPasses, terminalSites_valid hc hD, Bool.not_false, Bool.true_and,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  intro e _
  cases he : boxAllows (terminalBox c D) e
  · exact Or.inl rfl
  · exact Or.inr (hpass e ((boxAllows_terminalBox hc hD).mp (boxAllows_eq_true.mp he)))


/-- A rejected single flip forces its newly selected endpoint to be one of
the terminal sites in any accepted box containing the original choice. -/
theorem forcedSites_subset_terminalSites {D : Support} {pass : Choice → Bool}
    {box : TerminalBox} {e : Choice} (hbox : boxPasses D pass box = true)
    (he : BoxAllows box e) : forcedSites D pass e ⊆ terminalSites D box := by
  intro x hx
  simp only [forcedSites, List.mem_cons, List.mem_filterMap] at hx
  rcases hx with rfl | ⟨j, hj, hx⟩
  · exact List.mem_cons_self
  · have hw := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hbox).2 (flip e j) (choice_mem _)
    have hreject : pass (flip e j) = false := by
      cases hp : pass (flip e j) <;> simp [hp] at hx ⊢
    have hf : ¬ BoxAllows box (flip e j) := by
      intro h
      simp [hreject, boxAllows_eq_true.mpr h] at hw
    have hterminal : box j = some (flip e j j) := by
      apply Classical.byContradiction
      intro h
      apply hf
      intro i
      by_cases hij : i = j
      · simpa [hij] using h
      · simpa [flip,hij] using he i
    simp only [hreject, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hx
    subst x
    apply List.mem_cons_of_mem
    apply List.mem_filterMap.mpr
    exact ⟨j,hj,by simp [hterminal, endpoint]⟩

theorem forcedSites_sumFree_of_box {D : Support} {pass : Choice → Bool}
    {box : TerminalBox} {e : Choice} (hbox : boxPasses D pass box = true)
    (he : BoxAllows box e) : containsSum (forcedSites D pass e) = false := by
  have hfree : containsSum (terminalSites D box) = false := by
    simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp hbox).1
  have hsub := forcedSites_subset_terminalSites hbox he
  apply Bool.eq_false_iff.mpr
  intro hsum
  simp only [containsSum, List.any_eq_true, List.contains_iff_mem] at hsum
  obtain ⟨a,ha,b,hb,hs⟩ := hsum
  apply Bool.eq_false_iff.mp hfree
  simp only [containsSum, List.any_eq_true, List.contains_iff_mem]
  exact ⟨a,hsub ha,b,hsub hb,hsub hs⟩

/-- A proper word and admissible choice pass the terminal-box and
single-flip tests built from the 162-site selection filter. -/
theorem terminal_checks_of_admissible {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive162) {D : Support} (hD : ValidSupport D) (hcover : CoversMixed c D)
    {e : Choice} (he : Admissible c D e) :
    (∃ box ∈ terminalBoxes,
        boxPasses D (selectionPasses 162 D) box = true ∧ BoxAllows box e) ∧
      containsSum (forcedSites D (selectionPasses 162 D) e) = false := by
  have hbox := terminalBox_passes hc hD (fun _ => selectionPasses_of_admissible hc hfive hD hcover)
  have hmem := (boxAllows_terminalBox hc hD).mpr he
  exact ⟨⟨_, terminalBox_mem _, hbox, hmem⟩, forcedSites_sumFree_of_box hbox hmem⟩

end ClassicalSchur.Threshold162
