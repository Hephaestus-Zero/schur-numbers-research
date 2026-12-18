/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.ThreeSplitCertificate

/-!
# Extra restrictions from the orientations of the split labels

A triangle with a matched label and two chosen endpoints p, q has only
one possible matched label. Either signed difference between p and q
would give a forbidden ordinary sum because both endpoints of the
matched label have the triangle colour. A sum below 546 gives the same
contradiction. Thus p+q must be above 546 and determines the matched label.
-/
namespace ClassicalSchur.ThreeSplit
open ObstructionClosure546 GreedyEndpoint

theorem oriented_triangle {w : Nat → Fin 6} (hc : Proper w)
    {p q x y z : Nat} (hx : Label x) (hy : Label y) (hz : Label z)
    (hp : p = y ∨ p = 546-y) (hq : q = z ∨ q = 546-z)
    (hm : w x = w (546-x)) (he : w p = w x) (hf : w q = w x)
    (ht : Tri x y z) :
    546 < p+q ∧ x = MixedPairCore.rep 546 (p+q-546) := by
  unfold Label at hx hy hz
  have hpl : 1 ≤ p := by omega
  have hql : 1 ≤ q := by omega
  have forbid {a b c : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc' : c ≤ 546)
      (hab : w a = w b) (hbc : w b = w c) : a+b ≠ c := by
    intro h
    exact hc a b ha hb (by omega) ⟨hab, by rwa [h]⟩
  have h₁ := forbid hpl hx.1 (show q ≤ 546 by omega) he hf.symm
  have h₂ := forbid hql hx.1 (show p ≤ 546 by omega) hf he.symm
  have h₃ := forbid hpl (show 1 ≤ 546-x by omega) (show q ≤ 546 by omega)
    (he.trans hm) (hf.trans hm).symm
  have h₄ := forbid hql (show 1 ≤ 546-x by omega) (show p ≤ 546 by omega)
    (hf.trans hm) (he.trans hm).symm
  have h₅ := forbid hpl hql (show x ≤ 546 by omega) (he.trans hf.symm) hf
  have h₆ := forbid hpl hql (show 546-x ≤ 546 by omega) (he.trans hf.symm) (hf.trans hm)
  unfold Tri at ht
  unfold MixedPairCore.rep
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

/-- High endpoints are selected precisely at labels in H. -/
def orient (H : List Nat) (y : Nat) : Nat := if y ∈ H then 546-y else y

/-- A necessary condition on an outside core label and two labels of its
support block. There is at most one possible outside label per unordered
pair in the block, counting pairs with repetition. -/
def fromPair (H : List Nat) (x y z : Nat) : Bool :=
  let s := orient H y + orient H z
  decide (546 < s ∧ x = MixedPairCore.rep 546 (s-546))

instance (x y z : Nat) : Decidable (Tri x y z) := by unfold Tri; infer_instance

/-- Check every occurrence of an outside label, including coincident y,z. -/
def extraAllowed (S H P : List Nat) (x : Nat) : Bool :=
  S.contains x || P.all (fun y => P.all (fun z => !decide (Tri x y z) || fromPair H x y z))

def sumFree (X : List Nat) : Bool :=
  X.all fun x => X.all fun y => decide (x+y ∉ X)

/-- For a colour, take all its oriented support endpoints and both endpoints
of every outside label in its core. -/
def sites (S H P C : List Nat) : List Nat :=
  P.map (orient H) ++ ((C.filter fun x => decide (x ∉ S)).flatMap fun x => [x,546-x])

/-- One orientation of the whole support must work for every colour at once.
The low labels giving high chosen endpoints have the terminal colour. -/
def Oriented (S : List Nat) (d : Nat → Fin 5) (C : Fin 5 → List Nat) : Prop :=
  ∃ H ∈ choices S, sumFree H = true ∧ ∀ i,
    (C i).all (extraAllowed S H (block S d i)) = true ∧
    sumFree (sites S H (block S d i) (C i)) = true

private theorem sumFree_of_mono {w : Nat → Fin 6} (hc : Proper w)
    {X : List Nat} {i : Fin 6} (h : ∀ x ∈ X, 1 ≤ x ∧ x ≤ 546 ∧ w x = i) :
    sumFree X = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  apply decide_eq_true
  intro hz
  obtain ⟨hx', _, hxi⟩ := h x hx
  obtain ⟨hy', _, hyi⟩ := h y hy
  obtain ⟨_, hz', hzi⟩ := h (x+y) hz
  exact hc x y hx' hy' hz' ⟨hxi.trans hyi.symm, hyi.trans hzi.symm⟩

private def high (w : Nat → Fin 6) (S : List Nat) :=
  S.filter fun x => decide (w x = w 546)

private theorem orient_greedy {w : Nat → Fin 6} {S : List Nat} {x : Nat} (hx : x ∈ S) :
    w (orient (high w S) x) = greedy 546 w x := by
  simp only [orient, high, List.mem_filter, decide_eq_true_eq, hx, true_and, greedy]
  split <;> rfl

private theorem outside_matched {w : Nat → Fin 6} {S : List Nat}
    (hs : mixedLabels w ⊆ S) {x : Nat} (hx : Label x) (h : x ∉ S) :
    w x = w (546-x) ∧ greedy 546 w x = w x := by
  have e : w x = w (546-x) := by
    by_cases he : x = 273
    · subst x; rfl
    apply Classical.byContradiction
    intro hn
    exact h (hs (mem_mixedLabels.mpr ⟨hx.1, by have := hx.2; omega, hn⟩))
  exact ⟨e, by unfold greedy; split <;> simp [e]⟩

private theorem orient_cases (H : List Nat) (a : Nat) :
    orient H a = a ∨ orient H a = 546-a := by unfold orient; split <;> simp

private theorem extra_valid {w : Nat → Fin 6} (hc : Proper w) {S : List Nat}
    (hS : S ∈ supports) (hs : mixedLabels w ⊆ S) {i : Fin 5} {x : Nat}
    (hx : InCore (colour w) i x) :
    extraAllowed S (high w S) (block S (colour w) i) x = true := by
  apply Bool.or_eq_true_iff.mpr
  by_cases hxs : x ∈ S
  · exact .inl (List.contains_iff_mem.mpr hxs)
  right
  obtain ⟨hm, he⟩ := outside_matched hs hx.1 hxs
  have hh {a : Nat} (ha : a ∈ block S (colour w) i) :
      Label a ∧ w (orient (high w S) a) = w x := by
    obtain ⟨ha, hai⟩ := mem_block.mp ha
    have hal := labels_of_support hS a ha
    have hxl := hx.1
    unfold Label at hxl hal
    rw [orient_greedy (w := w) ha, ← he]
    exact ⟨hal, greedy_eq_of_colour_eq hc hal.1 (by omega) hxl.1 (by omega)
      (hai.trans hx.2.1.symm)⟩
  apply List.all_eq_true.mpr
  intro y hy
  apply List.all_eq_true.mpr
  intro z hz
  by_cases ht : Tri x y z
  · apply Bool.or_eq_true_iff.mpr
    right
    exact decide_eq_true (oriented_triangle hc hx.1 (hh hy).1 (hh hz).1
      (orient_cases _ y) (orient_cases _ z) hm (hh hy).2 (hh hz).2 ht)
  · simp [ht]

private theorem sites_valid {w : Nat → Fin 6} (hc : Proper w) {S : List Nat}
    (hS : S ∈ supports) (hs : mixedLabels w ⊆ S)
    {C : Fin 5 → List Nat} (he : Exact (colour w) C) (i : Fin 5) :
    sumFree (sites S (high w S) (block S (colour w) i) (C i)) = true := by
  let X := sites S (high w S) (block S (colour w) i) (C i)
  have hX (p : Nat) (hp : p ∈ X) :
      1 ≤ p ∧ p ≤ 546 ∧ ∃ x, Label x ∧ colour w x = i ∧ w p = greedy 546 w x := by
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨hx, hi⟩ := mem_block.mp hx
      have hl := labels_of_support hS x hx
      have hcase := orient_cases (high w S) x
      unfold Label at hl
      exact ⟨by omega, by omega, x, hl, hi, orient_greedy hx⟩
    · obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.mp h
      obtain ⟨hx, hxs⟩ := List.mem_filter.mp hx
      have hcore := (he i x).mp hx
      obtain ⟨hm, hg⟩ := outside_matched hs hcore.1 (of_decide_eq_true hxs)
      have hl := hcore.1
      unfold Label at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      refine ⟨by omega, by omega, x, hl, hcore.2.1, ?_⟩
      rcases hp' with rfl | rfl
      · exact hg.symm
      · exact hm.symm.trans hg.symm
  change sumFree X = true
  by_cases h : X = []
  · rw [h]; rfl
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil X h
  obtain ⟨_, _, x, hx, hi, heq⟩ := hX p hp
  apply sumFree_of_mono hc (i := w p)
  intro q hq
  obtain ⟨hl, hu, y, hy, hj, heq'⟩ := hX q hq
  unfold Label at hx hy
  exact ⟨hl, hu, heq'.trans ((greedy_eq_of_colour_eq hc hy.1 (by omega) hx.1 (by omega)
    (hj.trans hi.symm)).trans heq.symm)⟩

theorem oriented_of_exact {w : Nat → Fin 6} (hc : Proper w) {S : List Nat}
    (hS : S ∈ supports) (hs : mixedLabels w ⊆ S)
    {C : Fin 5 → List Nat} (he : Exact (colour w) C) : Oriented S (colour w) C := by
  refine ⟨high w S, filter_mem_choices _ _, sumFree_of_mono hc (i := w 546) ?_, ?_⟩
  · intro x hx
    obtain ⟨hx,heq⟩ := List.mem_filter.mp hx
    have hl := labels_of_support hS x hx
    exact ⟨hl.1, Nat.le_trans hl.2 (by decide), of_decide_eq_true heq⟩
  · intro i
    exact ⟨List.all_eq_true.mpr fun x hx => extra_valid hc hS hs ((he i x).mp hx),
      sites_valid hc hS hs he i⟩

/-- A smaller sufficient graph problem. Orientations are checked before
symmetry reduction, since multiplying by a unit can change their validity. -/
def OrientedGraphExclusions : Prop :=
  ∀ S ∈ supports, ∀ (d : Nat → Fin 5) (C : Fin 5 → List Nat),
    Covers d S → Row S d C → Exact d C → Oriented S d C → ContainsException C (d 182)

theorem four_le_of_oriented_exclusions (hg : OrientedGraphExclusions)
    {w : Nat → Fin 6} (hc : Proper w) : 4 ≤ (mixedLabels w).length := by
  by_cases h : (mixedLabels w).length ≤ 3
  · obtain ⟨S,hS,hs,C,hC,he⟩ := coverage hc h
    exact four_le_of_exception hc he
      (hg S hS _ C (greedy_covers hc hs) hC he (oriented_of_exact hc hS hs he))
  · omega

end ClassicalSchur.ThreeSplit
