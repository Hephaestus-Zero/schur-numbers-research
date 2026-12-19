/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.RobustSources545
import ClassicalSchur.LockedEdit545
import ClassicalSchur.LockedEncoding545

/-!
# Two-colour propagation and loss certificates

The root chooses the colour at 546 as the first colour. Each leaf stores
low-first 30-bit instructions, with fields z, x, y of ten bits apiece.
-/

namespace ClassicalSchur.Locked545

inductive PairTrace where
  | leaf (n bits : ℕ)
  | fork (x : ℕ) (l r : PairTrace)

private def pairMark (A z : ℕ) : ℕ := A ||| (1 <<< z)

/-- In the last case a double at z forbids the known colour at x. -/
private def pairRule (x y z : ℕ) : Bool :=
  (0 < x && x ≤ 546 && 0 < y && y ≤ 546 && 0 < z && z ≤ 546) &&
  (x + y == z || x + z == y || y + z == x || (x == y && 2 * z == x))

private def pairSteps (S : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | n + 1, bits, A, B =>
    let z := bits % 1024
    let x := (bits >>> 10) % 1024
    let y := (bits >>> 20) % 1024
    pairRule x y z && S.testBit z &&
      if A.testBit x && A.testBit y then
        A.testBit z || pairSteps S n (bits >>> 30) A (pairMark B z)
      else if B.testBit x && B.testBit y then
        B.testBit z || pairSteps S n (bits >>> 30) (pairMark A z) B
      else false

/-- A and B mark known occurrences of the two colours on S. -/
def checkPairTrace (S : ℕ) : PairTrace → ℕ → ℕ → Bool
  | .leaf n bits, A, B => pairSteps S n bits A B
  | .fork x l r, A, B =>
    (0 < x && x ≤ 546 && S.testBit x) &&
    checkPairTrace S l (pairMark A x) B && checkPairTrace S r A (pairMark B x)

private def PairMarks (v : ℕ → Fin 6) (a : Fin 6) (A : ℕ) : Prop :=
  ∀ i, A.testBit i = true → v i = a

private theorem PairMarks.add {v : ℕ → Fin 6} {a : Fin 6} {A z : ℕ}
    (h : PairMarks v a A) (hz : v z = a) : PairMarks v a (pairMark A z) := by
  intro i hi
  rw [pairMark, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hi
  rcases hi with hi | rfl
  · exact h i hi
  · exact hz

private theorem pairRule_forbids {v : ℕ → Fin 6} (hv : SchurColoring 546 v)
    {a : Fin 6} {x y z : ℕ} (hr : pairRule x y z = true)
    (hx : v x = a) (hy : v y = a) : v z ≠ a := by
  intro hz
  simp only [pairRule, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, he⟩ := hr
  rcases he with ((h | h) | h) | ⟨_, h⟩
  · exact hv x y h₁ h₃ (by omega) (hx.trans hy.symm) (by rw [h, hz, hx])
  · exact hv x z h₁ h₅ (by omega) (hx.trans hz.symm) (by rw [h, hy, hx])
  · exact hv y z h₃ h₅ (by omega) (hy.trans hz.symm) (by rw [h, hx, hy])
  · exact hv z z h₅ h₅ (by omega) rfl (by rw [show z + z = x by omega, hx, hz])

private theorem pairSteps_sound {v : ℕ → Fin 6} (hv : SchurColoring 546 v)
    {a b : Fin 6} {S : ℕ} (hp : ∀ x, S.testBit x = true → v x = a ∨ v x = b)
    {n bits A B : ℕ} (hA : PairMarks v a A) (hB : PairMarks v b B)
    (h : pairSteps S n bits A B = true) : False := by
  induction n generalizing bits A B with
  | zero => simp [pairSteps] at h
  | succ n ih =>
    simp only [pairSteps, Bool.and_eq_true] at h
    obtain ⟨⟨hr, hz⟩, h⟩ := h
    split at h
    · rename_i hxy
      have hn := pairRule_forbids hv hr (hA _ hxy.1) (hA _ hxy.2)
      rw [Bool.or_eq_true] at h
      exact ih hA (hB.add ((hp _ hz).resolve_left hn))
        (h.resolve_left fun he => hn (hA _ he))
    · split at h
      · rename_i hxy
        have hn := pairRule_forbids hv hr (hB _ hxy.1) (hB _ hxy.2)
        rw [Bool.or_eq_true] at h
        exact ih (hA.add ((hp _ hz).resolve_right hn)) hB
          (h.resolve_left fun he => hn (hB _ he))
      · contradiction

private theorem trace_contradiction {v : ℕ → Fin 6} (hv : SchurColoring 546 v)
    {a b : Fin 6} {S : ℕ} (hp : ∀ x, S.testBit x = true → v x = a ∨ v x = b)
    {t : PairTrace} {A B : ℕ} (hA : PairMarks v a A) (hB : PairMarks v b B)
    (h : checkPairTrace S t A B = true) : False := by
  induction t generalizing A B with
  | leaf n bits => exact pairSteps_sound hv hp hA hB h
  | fork x l r ihl ihr =>
    simp only [checkPairTrace, Bool.and_eq_true] at h
    rcases hp x h.1.1.2 with hx | hx
    · exact ihl (hA.add hx) hB h.1.2
    · exact ihr hA (hB.add hx) h.2

theorem checkPairTrace_sound {v : ℕ → Fin 6} (hv : SchurColoring 546 v)
    {a b : Fin 6} {S : ℕ} {t : PairTrace} (h546 : S.testBit 546 = true)
    (hp : ∀ x, S.testBit x = true → v x = a ∨ v x = b)
    (h : checkPairTrace S t (1 <<< 546) 0 = true) : False := by
  have hzero (c : Fin 6) : PairMarks v c 0 := by intro i hi; simp at hi
  have hstart : PairMarks v (v 546) (1 <<< 546) := by
    simpa [pairMark] using (hzero (v 546)).add (z := 546) rfl
  rcases hp 546 h546 with ha | hb
  · exact trace_contradiction hv hp (ha ▸ hstart) (hzero b) h
  · exact trace_contradiction hv (a := b) (b := a) (fun x hx => (hp x hx).symm)
      (hb ▸ hstart) (hzero a) h

/-- If both targets already have colour d, only the remaining fixed pin is charged. -/
private def singleLoss (p x d used u z : ℕ) : Bool :=
  decide (1 ≤ u ∧ u ≤ 545 ∧ 1 ≤ z ∧ z ≤ 546) && !used.testBit u &&
    ((p >>> (3 * (u - 1))) % 8 == d) && (u + z == x || u + x == z || x + z == u)

/-- Each thirty-bit record packs a fixed site u, a second site z and a target x.
If z is marked as a target, charge only u. Otherwise charge the pair of fixed sites. -/
def lossPack (p T d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, bits, used =>
    let u := bits % 1024
    let z := (bits >>> 10) % 1024
    let x := (bits >>> 20) % 1024
    T.testBit x && decide (1 ≤ x ∧ x ≤ 546) &&
      if T.testBit z then
        singleLoss p x d used u z && lossPack p T d k (bits >>> 30) (mark used u u)
      else
        validEdge p x d used u z && lossPack p T d k (bits >>> 30) (mark used u z)

private theorem lossPack_shrink {S : Finset ℕ} {m u v : ℕ}
    (mu : m.testBit u = false) (mv : m.testBit v = false) (hd : u ∈ S ∨ v ∈ S) :
    (S.filter fun i ↦ (mark m u v).testBit i = false).card <
      (S.filter fun i ↦ m.testBit i = false).card := by
  apply Finset.card_lt_card
  have spec (i : ℕ) : i ∈ S.filter (fun i ↦ (mark m u v).testBit i = false) ↔
      i ∈ S ∧ (m.testBit i = false ∧ u ≠ i) ∧ v ≠ i := by
    simp [mark, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]
  constructor
  · intro i hi
    obtain ⟨hiS, ⟨hm, _⟩, _⟩ := (spec i).mp hi
    exact Finset.mem_filter.mpr ⟨hiS, hm⟩
  · intro sub
    rcases hd with hu | hv
    · exact ((spec u).mp (sub (Finset.mem_filter.mpr ⟨hu, mu⟩))).2.1.2 rfl
    · exact ((spec v).mp (sub (Finset.mem_filter.mpr ⟨hv, mv⟩))).2.2 rfl

theorem lossPack_sound {K : List ℕ} {w v : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) {T q bits : ℕ} {d : Fin 6}
    (ha : ∀ x, T.testBit x = true → v x = π d)
    (hp : lossPack (pack K) T d.val q bits 0 = true) :
    q ≤ (changedFixedSitesOf K (π ∘ w) v (π d)).card := by
  let S := changedFixedSitesOf K (π ∘ w) v (π d)
  have fixed (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 545)
      (hd : (pack K >>> (3 * (i - 1))) % 8 = d.val) (hne : v i ≠ π d) : i ∈ S := by
    have hK := packed_fixed_digit hk hi hi'
    rw [hd] at hK
    have hw' : w i = d := Fin.ext (hw i d.val hi hi' hK d.isLt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hi'⟩, by simp [hK],
      by simp [hw'], by simpa [hw'] using Ne.symm hne⟩
  suffices h : ∀ m, lossPack (pack K) T d.val q bits m = true →
      q ≤ (S.filter fun i ↦ m.testBit i = false).card by
    simpa [S] using h 0 hp
  clear hp
  induction q generalizing bits with
  | zero => exact fun _ _ ↦ Nat.zero_le _
  | succ k ih =>
    intro m h
    let u := bits % 1024
    let z := (bits >>> 10) % 1024
    let x := (bits >>> 20) % 1024
    change (T.testBit x && decide (1 ≤ x ∧ x ≤ 546) &&
      if T.testBit z then
        singleLoss (pack K) x d.val m u z && lossPack (pack K) T d.val k (bits >>> 30) (mark m u u)
      else
        validEdge (pack K) x d.val m u z && lossPack (pack K) T d.val k (bits >>> 30) (mark m u z))
      = true at h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ht, hx, hx'⟩, he⟩ := h
    split at he
    · rename_i htz
      simp only [singleLoss, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        beq_iff_eq, Bool.or_eq_true] at he
      obtain ⟨⟨⟨⟨⟨hu, hu', hz, hz'⟩, mu⟩, pu⟩, eq⟩, hr⟩ := he
      have hd : v u ≠ π d := by
        intro same
        have a := same.trans (ha x ht).symm
        have b := (ha z htz).trans (ha x ht).symm
        rcases eq with (e | e) | e
        · exact hv u z hu hz (by omega) (a.trans b.symm) (by rw [e, a])
        · exact hv u x hu hx (by omega) a (by rw [e, a, b])
        · exact hv x z hx hz (by omega) b.symm (by rw [e, a])
      have hs := lossPack_shrink mu mu (Or.inl (fixed u hu hu' pu hd))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih _ hr) hs)
    · rw [Bool.and_eq_true] at he
      obtain ⟨he, hr⟩ := he
      simp only [validEdge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        beq_iff_eq, Bool.or_eq_true] at he
      obtain ⟨⟨⟨⟨⟨⟨hu, hu', hz, hz'⟩, mu⟩, mz⟩, pu⟩, pz⟩, eq⟩ := he
      have hd : v u ≠ π d ∨ v z ≠ π d := by
        by_contra! same
        have a := same.1.trans (ha x ht).symm
        have b := same.2.trans (ha x ht).symm
        rcases eq with ((e | e) | e) | e
        · exact hv u z hu hz (by omega) (a.trans b.symm) (by rw [e, a])
        · exact hv u x hu hx (by omega) a (by rw [e, a, b])
        · exact hv z x hz hx (by omega) b (by rw [e, a, b])
        · exact hv x x hx hx (by omega) rfl (by rw [e, a])
      have hs := lossPack_shrink mu mz (hd.imp (fixed u hu hu' pu) (fixed z hz hz' pz))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih _ hr) hs)

end ClassicalSchur.Locked545
