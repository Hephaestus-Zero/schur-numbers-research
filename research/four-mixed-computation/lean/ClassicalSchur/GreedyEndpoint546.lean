/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.MixedPairCore
import ClassicalSchur.ObstructionClosure546

/-!
# Greedy endpoints for complementary pairs

The endpoint lemma in `research/five-split-strengthening/README.md`.
For M = 3q and 1 ≤ m ≤ M/2 the unsigned translates of m by ±q are
`rep M (m+q)` and `offset q m`. Both expressions already lie in [0,M/2].
-/

namespace ClassicalSchur.GreedyEndpoint
open MixedPairCore

variable {k n q m : Nat} {c : Nat → Fin k}

/-- The unsigned distance between two natural numbers. -/
def offset (q m : Nat) : Nat := (m-q) + (q-m)

/-- Prefer the smaller endpoint unless it has the colour of the last site. -/
def greedy (n : Nat) (c : Nat → Fin k) (a : Nat) : Fin k :=
  if c a = c n then c (n-a) else c a

private theorem endpoints {a : Nat} {A : Fin k} (h : greedy n c a = A) :
    c a = A ∨ c (n-a) = A := by
  unfold greedy at h
  split at h
  · exact Or.inr h
  · exact Or.inl h

private theorem forbid (hc : Proper n c) {a b s : Nat} {A : Fin k}
    (ha : 0 < a) (hb : 0 < b) (hs : s ≤ n) (he : a+b = s)
    (ca : c a = A) (cb : c b = A) (cs : c s = A) : False := by
  subst s
  exact hc a b ha hb hs ⟨ca.trans cb.symm, cb.trans cs.symm⟩

/-- If m is matched in the colour at p, both orientations of p+m are blocked
when p+m lies strictly below n. -/
private theorem blocked (hc : Proper n c) {p : Nat} {A : Fin k}
    (hp : 0 < p) (hm : 0 < m) (hs : p+m < n)
    (cp : c p = A) (cm : c m = A) (cm' : c (n-m) = A) :
    greedy n c (rep n (p+m)) ≠ A := by
  intro h
  have he : c (p+m) = A ∨ c (n-(p+m)) = A := by
    have e := endpoints h
    by_cases hle : p+m ≤ n-(p+m)
    · rwa [rep, Nat.min_eq_left hle] at e
    · rw [rep, Nat.min_eq_right (by omega : n-(p+m) ≤ p+m),
        show n-(n-(p+m)) = p+m by omega] at e
      exact e.symm
  rcases he with e | e
  · exact forbid hc hp hm (Nat.le_of_lt hs) rfl cp cm e
  · exact forbid hc hp (by omega) (by omega) (by omega) cp e cm'

/-- A monochromatic orbit in the greedy colour of q can contain only splits.
The label m may be the midpoint, including the case m-q = 2q-m. -/
theorem mixed_of_greedy_orbit (hc : Proper (3*q) c)
    (hq : 0 < q) (hm : 1 ≤ m) (hb : 2*m ≤ 3*q) (hne : m ≠ q)
    (h0 : greedy (3*q) c m = greedy (3*q) c q)
    (hplus : greedy (3*q) c (rep (3*q) (m+q)) = greedy (3*q) c q)
    (hminus : greedy (3*q) c (offset q m) = greedy (3*q) c q) :
    Mixed (3*q) c m := by
  intro hmatch
  let A := greedy (3*q) c q
  have both : c m = A ∧ c (3*q-m) = A := by
    rcases endpoints h0 with e | e
    · exact ⟨e, hmatch.symm.trans e⟩
    · exact ⟨hmatch.trans e, e⟩
  have last : c q = c (3*q) := by
    apply Classical.byContradiction
    intro h
    have cp : c q = A := by simp [A, greedy, h]
    exact blocked hc hq hm (by omega) cp both.1 both.2 (by rwa [Nat.add_comm q m])
  have cp : c (2*q) = A := by
    simp [A, greedy, last, show 3*q-q = 2*q by omega]
  have hlarge : q < m := by
    apply Classical.byContradiction
    intro h
    have e : rep (3*q) (2*q+m) = offset q m := by unfold rep offset; omega
    exact blocked hc (by omega) hm (by omega) cp both.1 both.2 (by rwa [e])
  -- Now x = m-q and y = 2q-m satisfy x+(3q-m) = y+m = 2q.
  have hx : c (offset q m) = c (3*q) := by
    apply Classical.byContradiction
    intro he
    have cx : c (offset q m) = A := by simpa [A, greedy, he] using hminus
    exact forbid hc (by unfold offset; omega) (by omega) (by omega)
      (by unfold offset; omega) cx both.2 cp
  have hy : c (rep (3*q) (m+q)) = c (3*q) := by
    apply Classical.byContradiction
    intro he
    have cy : c (rep (3*q) (m+q)) = A := by simpa [A, greedy, he] using hplus
    exact forbid hc (by unfold rep; omega) hm (by omega)
      (by unfold rep; omega) cy both.1 cp
  exact forbid hc (by unfold offset; omega) (by unfold rep; omega) (by omega)
    (by unfold offset rep; omega) hx hy last

section Word546

variable {w : Nat → Fin 6}

/-- Apply the existing endpoint selector, then delete the last site's colour. -/
def colour (w : Nat → Fin 6) (m : Nat) : Fin 5 :=
  ColourPresence.encode (w 546) (w (selected (n := 546) w m))

theorem selected_eq_greedy (w : Nat → Fin 6) (n a : Nat) :
    w (selected (n := n) w a) = greedy n w a := by
  unfold selected greedy
  split <;> rfl

/-- Decoding never identifies two different chosen colours at positive labels. -/
theorem greedy_eq_of_colour_eq (hc : ObstructionClosure546.Proper w)
    {a b : Nat} (ha : 0 < a) (ha' : a < 546) (hb : 0 < b) (hb' : b < 546)
    (h : colour w a = colour w b) : greedy 546 w a = greedy 546 w b := by
  rw [← selected_eq_greedy, ← selected_eq_greedy]
  exact ColourPresence.encode_injective
    (selected_available (c := w) (n := 546) hc ha ha').1
    (selected_available (c := w) (n := 546) hc hb hb').1 h

/-- The endpoint rule for the actual five-colour projection of a six-colour word. -/
theorem mixed_of_orbit (hc : ObstructionClosure546.Proper w) {m : Nat}
    (hm : 1 ≤ m) (hb : m ≤ 273) (hne : m ≠ 182)
    (h0 : colour w m = colour w 182)
    (hplus : colour w (rep 546 (m+182)) = colour w 182)
    (hminus : colour w (offset 182 m) = colour w 182) :
    Mixed 546 w m := by
  have decode {a : Nat} (ha : 0 < a) (hb : a < 546)
      (h : colour w a = colour w 182) : greedy 546 w a = greedy 546 w 182 :=
    greedy_eq_of_colour_eq hc ha hb (by decide) (by decide) h
  exact mixed_of_greedy_orbit (q := 182) (c := w) hc (by decide) hm (by omega) hne
    (decode hm (by omega) h0)
    (decode (by unfold rep; omega) (by unfold rep; omega) hplus)
    (decode (by unfold offset; omega) (by unfold offset; omega) hminus)

/-- The midpoint is matched, so this two-label orbit is excluded regardless
of the total number of splits. -/
theorem midpoint_impossible (hc : ObstructionClosure546.Proper w)
    (h91 : colour w 91 = colour w 182) (h273 : colour w 273 = colour w 182) :
    False :=
  mixed_of_orbit hc (m := 273) (by decide) (by decide) (by decide) h273 h91 h91 rfl

/-- Parametrize a folded coset by its smallest member. The exceptional coset
at a = 91 contains the singleton 273, which cannot be mixed. Otherwise
its three splits and the compulsory split at 182 give four distinct labels. -/
theorem four_le_of_fixed_orbit (hc : ObstructionClosure546.Proper w) {a : Nat}
    (ha : 1 ≤ a) (hb : a ≤ 91)
    (h1 : colour w a = colour w 182)
    (h2 : colour w (182-a) = colour w 182)
    (h3 : colour w (182+a) = colour w 182) :
    4 ≤ (ObstructionClosure546.mixedLabels w).length := by
  have s3 := mixed_of_orbit hc (m := 182+a) (by omega) (by omega) (by omega) h3
    (by rwa [show rep 546 (182+a+182) = 182-a by unfold rep; omega])
    (by rwa [show offset 182 (182+a) = a by unfold offset; omega])
  have hlt : a < 91 := by
    by_cases he : a = 91
    · subst a
      exact False.elim (midpoint_impossible hc h1 h3)
    · omega
  have s1 := mixed_of_orbit hc ha (by omega) (by omega) h1
    (by rwa [show rep 546 (a+182) = 182+a by unfold rep; omega])
    (by rwa [show offset 182 a = 182-a by unfold offset; omega])
  have s2 := mixed_of_orbit hc (m := 182-a) (by omega) (by omega) (by omega) h2
    (by rwa [show rep 546 (182-a+182) = 182+a by unfold rep; omega])
    (by rwa [show offset 182 (182-a) = a by unfold offset; omega])
  have sq : Mixed 546 w 182 :=
    fun h => hc 182 182 (by decide) (by decide) (by decide) ⟨rfl, h⟩
  have nd : [a, 182-a, 182, 182+a].Nodup := by
    simp [List.nodup_cons]
    omega
  have incl : [a, 182-a, 182, 182+a] ⊆ ObstructionClosure546.mixedLabels w := by
    intro s hs
    apply ObstructionClosure546.mem_mixedLabels.mpr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨ha, by omega, s1⟩
    · exact ⟨by omega, by omega, s2⟩
    · exact ⟨by decide, by decide, sq⟩
    · exact ⟨by omega, by omega, s3⟩
  exact nd.length_le_of_subset incl

/-- An orbit obstruction may be specified starting at any one of its labels. -/
theorem four_le_of_orbit (hc : ObstructionClosure546.Proper w) {m : Nat}
    (hm : 1 ≤ m) (hb : m ≤ 273) (hne : m ≠ 182)
    (h0 : colour w m = colour w 182)
    (hplus : colour w (rep 546 (m+182)) = colour w 182)
    (hminus : colour w (offset 182 m) = colour w 182) :
    4 ≤ (ObstructionClosure546.mixedLabels w).length := by
  by_cases small : m ≤ 91
  · exact four_le_of_fixed_orbit hc hm small h0
      (by rw [show 182-m = offset 182 m by unfold offset; omega]; exact hminus)
      (by rw [show 182+m = rep 546 (m+182) by unfold rep; omega]; exact hplus)
  by_cases below : m < 182
  · exact four_le_of_fixed_orbit hc (a := 182-m) (by omega) (by omega)
      (by rw [show 182-m = offset 182 m by unfold offset; omega]; exact hminus)
      (by rw [show 182-(182-m) = m by omega]; exact h0)
      (by rw [show 182+(182-m) = rep 546 (m+182) by unfold rep; omega]; exact hplus)
  · exact four_le_of_fixed_orbit hc (a := m-182) (by omega) (by omega)
      (by rw [show m-182 = offset 182 m by unfold offset; omega]; exact hminus)
      (by rw [show 182-(m-182) = rep 546 (m+182) by unfold rep; omega]; exact hplus)
      (by rw [show 182+(m-182) = m by omega]; exact h0)

end Word546

/-- Zero-based finite words use the existing position convention of
`ObstructionClosure546.extendWord` for both the projection and the count. -/
theorem four_le_of_word_orbit {w : Fin 546 → Fin 6}
    (hc : ObstructionClosure546.ProperWord w) {m : Nat}
    (hm : 1 ≤ m) (hb : m ≤ 273) (hne : m ≠ 182)
    (h0 : colour (ObstructionClosure546.extendWord w) m =
      colour (ObstructionClosure546.extendWord w) 182)
    (hplus : colour (ObstructionClosure546.extendWord w) (rep 546 (m+182)) =
      colour (ObstructionClosure546.extendWord w) 182)
    (hminus : colour (ObstructionClosure546.extendWord w) (offset 182 m) =
      colour (ObstructionClosure546.extendWord w) 182) :
    4 ≤ (ObstructionClosure546.mixedLabels (ObstructionClosure546.extendWord w)).length :=
  four_le_of_orbit ((ObstructionClosure546.proper_extendWord w).mpr hc)
    hm hb hne h0 hplus hminus

end ClassicalSchur.GreedyEndpoint
