/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Midpoint
import ClassicalSchur.LockedData545

/-!
# Disjoint supports for changes to a pinned word

A history records known colours in a proper target on 1 through 546, starting
with the colour of 546. A charge reserves one or two fixed source sites and
forces a change on at least one of them. A split explores every possible
departure forced by a known colour. Splits make no charge, so they can use
a previously reserved support without counting the same change again.
-/
namespace ClassicalSchur.Locked545

def mark (m u v : ℕ) := m ||| (1 <<< u) ||| (1 <<< v)

def validEdge (p t j m u v : ℕ) : Bool :=
  decide (1 ≤ u ∧ u ≤ 545 ∧ 1 ≤ v ∧ v ≤ 545) &&
  !m.testBit u && !m.testBit v &&
  ((p >>> (3 * (u - 1))) % 8 == j) &&
  ((p >>> (3 * (v - 1))) % 8 == j) &&
  (u + v == t || u + t == v || v + t == u || t + t == u)

/-- The source and target differ here, and no earlier charge used this site. -/
def changes (w f : ℕ → Fin 6) (m : ℕ) :=
  (Finset.Icc 1 545).filter fun i => m.testBit i = false ∧ w i ≠ f i

private theorem shrink {w f : ℕ → Fin 6} {m u v : ℕ}
    (hu : 1 ≤ u ∧ u ≤ 545) (hv : 1 ≤ v ∧ v ≤ 545)
    (mu : m.testBit u = false) (mv : m.testBit v = false)
    (hd : w u ≠ f u ∨ w v ≠ f v) :
    (changes w f (mark m u v)).card < (changes w f m).card := by
  apply Finset.card_lt_card
  have spec (i : ℕ) : i ∈ changes w f (mark m u v) ↔
      (1 ≤ i ∧ i ≤ 545) ∧ ((m.testBit i = false ∧ u ≠ i) ∧ v ≠ i) ∧ w i ≠ f i := by
    simp [changes, mark, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]
  constructor
  · intro i hi
    obtain ⟨b, ⟨⟨h,_⟩,_⟩,d⟩ := (spec i).mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr b,h,d⟩
  · intro sub
    rcases hd with h|h
    · exact ((spec u).mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hu,mu,h⟩))).2.1.1.2 rfl
    · exact ((spec v).mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hv,mv,h⟩))).2.1.2 rfl

private theorem validEdge_forces_change {w f : ℕ → Fin 6} {p t m u v : ℕ}
    (decode : ∀ i, 1 ≤ i → i ≤ 545 → ∀ j : Fin 6,
      (p >>> (3 * (i - 1))) % 8 = j.val → w i = j)
    (hf : SchurColoring 546 f) (ht : 1 ≤ t ∧ t ≤ 546)
    (he : validEdge p t (f t).val m u v = true) :
    (1 ≤ u ∧ u ≤ 545) ∧ (1 ≤ v ∧ v ≤ 545) ∧ (f u ≠ f t ∨ f v ≠ f t) ∧
      (changes w f (mark m u v)).card < (changes w f m).card := by
  simp only [validEdge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_iff_eq, Bool.or_eq_true] at he
  obtain ⟨⟨⟨⟨⟨⟨hu, hu', hv, hv'⟩, mu⟩, mv⟩, pu⟩, pv⟩, heq⟩ := he
  have hd : f u ≠ f t ∨ f v ≠ f t := by
    by_contra! same
    obtain ⟨a, b⟩ := same
    rcases heq with ((e | e) | e) | e
    · exact hf u v hu hv (by omega) (a.trans b.symm) (by rw [e, a])
    · exact hf u t hu ht.1 (by omega) a (by rw [e, a, b])
    · exact hf v t hv ht.1 (by omega) b (by rw [e, a, b])
    · exact hf t t ht.1 ht.1 (by omega) rfl (by rw [e, a])
  refine ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩, hd, shrink ⟨hu, hu'⟩ ⟨hv, hv'⟩ mu mv ?_⟩
  exact hd.imp (fun h h' => h (h'.symm.trans (decode u hu hu' (f t) pu)))
    (fun h h' => h (h'.symm.trans (decode v hv hv' (f t) pv)))

private def validPinnedEdge (p t j m u s : ℕ) : Bool :=
  decide (1 ≤ u ∧ u ≤ 545) &&
  !m.testBit u &&
  ((p >>> (3 * (u - 1))) % 8 == j) &&
  (t + s == u || t + u == s || s + u == t)

private theorem validPinnedEdge_shrinks {w f : ℕ → Fin 6} {p t m u s : ℕ}
    (decode : ∀ i, 1 ≤ i → i ≤ 545 → ∀ j : Fin 6,
      (p >>> (3 * (i - 1))) % 8 = j.val → w i = j)
    (hf : SchurColoring 546 f) (ht : 1 ≤ t ∧ t ≤ 546) (hs : 1 ≤ s ∧ s ≤ 546)
    (hue : f s = f t) (he : validPinnedEdge p t (f t).val m u s = true) :
    (changes w f (mark m u u)).card < (changes w f m).card := by
  simp only [validPinnedEdge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_iff_eq, Bool.or_eq_true] at he
  obtain ⟨⟨⟨⟨hu, hu'⟩, mu⟩, pu⟩, hsum⟩ := he
  have hd : f u ≠ f t := by
    intro same
    rcases hsum with (e | e) | e
    · exact hf t s ht.1 hs.1 (by omega) hue.symm (by rw [e, same])
    · exact hf t u ht.1 hu (by omega) same.symm (by rw [e, hue])
    · exact hf s u hs.1 hu (by omega) (hue.trans same.symm) (by rw [e, hue])
  exact shrink ⟨hu, hu'⟩ ⟨hu, hu'⟩ mu mu
    (Or.inl fun h => hd (h.symm.trans (decode u hu hu' (f t) pu)))

private def validKnownChange (p t j m u : ℕ) : Bool :=
  let old := (p >>> (3 * (u - 1))) % 8
  decide (u = t ∧ 1 ≤ u ∧ u ≤ 545) && !m.testBit u && decide (old < 6 ∧ old ≠ j)

private theorem validKnownChange_shrinks {w f : ℕ → Fin 6} {p t m u : ℕ}
    (decode : ∀ i, 1 ≤ i → i ≤ 545 → ∀ j : Fin 6,
      (p >>> (3 * (i - 1))) % 8 = j.val → w i = j)
    (he : validKnownChange p t (f t).val m u = true) :
    (changes w f (mark m u u)).card < (changes w f m).card := by
  simp only [validKnownChange, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at he
  obtain ⟨⟨⟨eq, hu, hu'⟩, mu⟩, hd, hne⟩ := he
  subst u
  let old : Fin 6 := ⟨_, hd⟩
  have oldSpec : w t = old := decode t hu hu' old rfl
  exact shrink ⟨hu, hu'⟩ ⟨hu, hu'⟩ mu mu
    (Or.inl fun h => hne (congrArg Fin.val (oldSpec.symm.trans h)))

/-- The exact statement certified at a continuation of the search. -/
def Continuation (p : ℕ) (A : List (ℕ × ℕ)) (m n : ℕ) : Prop :=
  ∀ w f : ℕ → Fin 6,
    (∀ i, 1 ≤ i → i ≤ 545 → ∀ j : Fin 6,
      (p >>> (3 * (i - 1))) % 8 = j.val → w i = j) →
    SchurColoring 546 f →
    (∀ tj ∈ A, (1 ≤ tj.1 ∧ tj.1 ≤ 546) ∧ (f tj.1).val = tj.2) →
    n ≤ (changes w f m).card

/-- A proof tree with optional separately verified subtrees.
For a charge, `a` selects a known site. The second field `v` encodes
a direct change at `u` when zero, a second source site when in 1 through
545, and a known site of the same target colour at index `v - 546` otherwise.
A split uses the two fixed sites `u,v` and history entry `a`. -/
inductive Repack where
  | proved (p : ℕ) (A : List (ℕ × ℕ)) (m n : ℕ) (proof : Continuation p A m n)
  | done
  | charge (u v a : ℕ) (sub : Repack)
  | split (u v a : ℕ) (left right : ℕ → Repack)

def rsingle (u a : ℕ) (left : ℕ → Repack) : Repack := .split u u a left left

/-- Check a tree against the packed source, target history, reserved sites
and outstanding number of changes. A proved subtree must match all four. -/
def recheck (p : ℕ) : Repack → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | .proved p' A' m' n' _, A, m, n => decide (p = p' ∧ A = A' ∧ m = m' ∧ n = n')
  | .done, _, _, n => n == 0
  | .charge u v a sub, A, m, n =>
    match A[a]? with
    | none => false
    | some (t, j) =>
      if v = 0 then
        validKnownChange p t j m u && recheck p sub A (mark m u u) (n-1)
      else if v ≤ 545 then
        validEdge p t j m u v && recheck p sub A (mark m u v) (n-1)
      else
        match A[v-546]? with
        | none => false
        | some (s, k) =>
          k == j && validPinnedEdge p t j m u s && recheck p sub A (mark m u u) (n-1)
  | .split u v a l r, A, m, n =>
    match A[a]? with
    | none => false
    | some (t, j) =>
      validEdge p t j 0 u v &&
      (List.range 6).all fun k => k == j ||
        (recheck p (l k) ((u, k) :: A) m n &&
          recheck p (r k) ((v, k) :: A) m n)

/-- Every accepted tree forces the requested number of unreserved changes.
Only pinned digits need decoding. The source need not be proper. -/
theorem recheck_sound {w f : ℕ → Fin 6} {p : ℕ}
    (decode : ∀ i, 1 ≤ i → i ≤ 545 → ∀ j : Fin 6,
      (p >>> (3 * (i - 1))) % 8 = j.val → w i = j)
    (hf : SchurColoring 546 f) (tree : Repack) (A : List (ℕ × ℕ)) (m n : ℕ)
    (hA : ∀ tj ∈ A, (1 ≤ tj.1 ∧ tj.1 ≤ 546) ∧ (f tj.1).val = tj.2)
    (h : recheck p tree A m n = true) :
    n ≤ (changes w f m).card := by
  induction tree generalizing A m n with
  | proved p' A' m' n' hbound =>
    simp only [recheck, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact hbound w f decode hf hA
  | done => simp [recheck] at h; omega
  | charge u v a sub ih =>
    cases hentry : A[a]? with
    | none => simp [recheck, hentry] at h
    | some entry =>
      obtain ⟨t, j⟩ := entry
      obtain ⟨ht, htj⟩ := hA (t, j) (List.mem_of_getElem? hentry)
      by_cases hz : v = 0
      · subst v
        simp only [recheck, hentry, ↓reduceIte, Bool.and_eq_true] at h
        have he : validKnownChange p t (f t).val m u = true := by
          simpa only [htj] using h.1
        have hs := validKnownChange_shrinks decode he
        have hi := ih A _ _ hA h.2
        omega
      · by_cases hv : v ≤ 545
        · simp only [recheck, hentry, hz, hv, ↓reduceIte, Bool.and_eq_true] at h
          have he : validEdge p t (f t).val m u v = true := by
            simpa only [htj] using h.1
          obtain ⟨_, _, _, hs⟩ := validEdge_forces_change decode hf ht he
          have hi := ih A _ _ hA h.2
          omega
        · cases hsecond : A[v-546]? with
          | none => simp [recheck, hentry, hz, hv, hsecond] at h
          | some second =>
            obtain ⟨s, k⟩ := second
            obtain ⟨hs, hsk⟩ := hA (s, k) (List.mem_of_getElem? hsecond)
            simp only [recheck, hentry, hz, hv, ↓reduceIte, hsecond, Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨sameHue, he⟩, hsub⟩ := h
            have hue : f s = f t := Fin.ext (hsk.trans (sameHue.trans htj.symm))
            have hpin : validPinnedEdge p t (f t).val m u s = true := by
              simpa only [htj] using he
            have hshrink := validPinnedEdge_shrinks decode hf ht hs hue hpin
            have hi := ih A _ _ hA hsub
            omega
  | split u v a l r il ir =>
    cases hentry : A[a]? with
    | none => simp [recheck, hentry] at h
    | some entry =>
      obtain ⟨t, j⟩ := entry
      obtain ⟨ht, htj⟩ := hA (t, j) (List.mem_of_getElem? hentry)
      simp only [recheck, hentry, Bool.and_eq_true, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨he, all⟩ := h
      have hedge : validEdge p t (f t).val 0 u v = true := by
        simpa only [htj] using he
      obtain ⟨hu, hv, hchanged, _⟩ := validEdge_forces_change decode hf ht hedge
      have push (x : ℕ) (hx : 1 ≤ x ∧ x ≤ 545) :
          ∀ tj ∈ (x, (f x).val) :: A, (1 ≤ tj.1 ∧ tj.1 ≤ 546) ∧ (f tj.1).val = tj.2 := by
        intro tj htj
        rcases List.mem_cons.mp htj with rfl | old
        · exact ⟨⟨hx.1, by omega⟩, rfl⟩
        · exact hA _ old
      rcases hchanged with hleft | hright
      · have ne : (f u).val ≠ j := fun e => hleft (Fin.ext (e.trans htj.symm))
        exact il _ _ m n (push u hu) ((all _ (f u).isLt).resolve_left ne).1
      · have ne : (f v).val ≠ j := fun e => hright (Fin.ext (e.trans htj.symm))
        exact ir _ _ m n (push v hv) ((all _ (f v).isLt).resolve_left ne).2

/-- Discharge one subtree separately. The parent must recover the same
pattern, known colours, reserved sites and remaining target. -/
def certify (p : ℕ) (A : List (ℕ × ℕ)) (m n : ℕ) (tree : Repack)
    (h : recheck p tree A m n = true) : Repack :=
  .proved p A m n (fun _ _ decode hf hA => recheck_sound decode hf tree A m n hA h)

/-- Each charge has two ten-bit fields and a four-bit history index, low bits first. -/
def rechain : ℕ → ℕ → Repack → Repack
  | 0, _, tree => tree
  | n+1, z, tree =>
    .charge (z % 1024) ((z >>> 10) % 1024) ((z >>> 20) % 16) (rechain n (z >>> 24) tree)

def rsix (a b c d e f : Repack) : ℕ → Repack
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

section Controls

example : recheck 0 (.charge 1 545 0 .done) [(546, 0)] 0 1 = true := by decide

example : recheck 0 (.charge 4 546 0 .done) [(2, 0)] 0 1 = true := by decide

example : recheck 0 (.charge 3 547 0 .done) [(5, 0), (2, 0)] 0 1 = true := by decide

example : recheck 0 (.charge 3 547 0 .done) [(5, 0), (2, 1)] 0 1 = false := by decide

example : recheck 0 (.charge 3 547 0 .done) [(5, 0)] 0 1 = false := by decide

example : recheck 0 (.charge 4 546 1 .done) [(2, 0)] 0 1 = false := by decide

example : recheck 0 (.charge 3 547 0 .done) [(5, 0), (2, 0)] (1 <<< 3) 1 = false := by decide

example : rechain 2 ((3 + (547 <<< 10)) + ((4 + (546 <<< 10) + (1 <<< 20)) <<< 24)) .done =
    .charge 3 547 0 (.charge 4 546 1 .done) := rfl

example : recheck 0
    (.split 2 3 1 (fun k => if k = 0 then .charge 0 0 0 .done else .done) (fun _ => .done))
    [(10, 5), (5, 0)] (1 <<< 2) 0 = true := by decide

example : recheck 0
    (.split 2 3 1 (fun k => if k = 3 then .charge 0 0 0 .done else .done) (fun _ => .done))
    [(10, 5), (5, 0)] 0 0 = false := by decide

example : recheck 0 (.split 2 4 1 (fun _ => .done) (fun _ => .done)) [(10, 5), (5, 0)] 0 0 =
    false := by decide

example : recheck 0 (rsingle 2 0 (fun _ => .done)) [(1, 0)] 0 0 = true := by decide

example : recheck 1 (.charge 1 0 0 .done) [(1, 0)] 0 1 = true := by decide

example : recheck 1 (.charge 1 0 0 .done) [(2, 0)] 0 1 = false := by decide

example : recheck 1 (.charge 1 0 0 .done) [(1, 1)] 0 1 = false := by decide

example : recheck 6 (.charge 1 0 0 .done) [(1, 0)] 0 1 = false := by decide

example : recheck 1 (.charge 1 0 0 .done) [(1, 0)] (1 <<< 1) 1 = false := by decide

private def localLeaf := certify 0 [(546, 0)] 0 1 (.charge 1 545 0 .done) (by decide +kernel)

example : recheck 0 localLeaf [(546, 0)] 0 1 = true := by decide +kernel
example : recheck 1 localLeaf [(546, 0)] 0 1 = false := by decide +kernel
example : recheck 0 localLeaf [(545, 0)] 0 1 = false := by decide +kernel
example : recheck 0 localLeaf [(546, 0)] 2 1 = false := by decide +kernel
example : recheck 0 localLeaf [(546, 0)] 0 2 = false := by decide +kernel

end Controls

/-- Uniform target for every pattern and terminal colour. -/
def editBound (_K : List ℕ) (_c : ℕ) : ℕ := 60

def pass (K : List ℕ) (g : ℕ → Repack) : Bool :=
  (List.range 6).all fun c => recheck (pack K) (g c) [(546, c)] 0 (editBound K c)

end ClassicalSchur.Locked545
