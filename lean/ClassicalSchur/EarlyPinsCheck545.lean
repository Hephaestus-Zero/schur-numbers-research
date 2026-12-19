/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.UnitImageCheck545
import ClassicalSchur.ColouringRules
import ClassicalSchur.LockedEncoding545

/-!
# Propagation from an initial segment of a locked pattern

A step names a site and gives one blocking site per excluded colour.
If the current site x took colour d, the known site p of colour d
would form a monochromatic sum with the site at distance |p - x|.
When p = 2x no additional site is needed. A step may also use a
different colour already assigned at x. All offsets use ordinary
positive Schur sums through 546, including doubles.

The first check proves the impossibility of retaining an entire prefix
of fixed sites. The second counts necessary changes by checking several
subsets of the prefix and bounding how often any one site occurs.
-/

namespace ClassicalSchur.Locked545.EarlyPins

open ImageCheck

/-- A code p above 546 can refer to a known colour at x, encoded as 600 + c. -/
def blocks (m x d p : ℕ) : Bool :=
  if p ≤ 546 then
    decide (1 ≤ p ∧ p ≠ x) && m.testBit (6 * p + d) &&
      (p == 2 * x || m.testBit (6 * (p - x + (x - p)) + d))
  else
    decide (600 ≤ p ∧ p < 606 ∧ p - 600 ≠ d) && m.testBit (6 * x + (p - 600))

variable {w : ℕ → Fin 6} {m : ℕ}

theorem blocks_sound (hw : SchurColoring 546 w) (hm : Known m w)
    {x p : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 546) :
    blocks m x (w x).val p ≠ true := by
  intro hb
  unfold blocks at hb
  split at hb
  · rename_i hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hb
    obtain ⟨⟨⟨hl, hn⟩, he⟩, hd⟩ := hb
    have hc : w p = w x := Fin.ext (hm p _ (w x).isLt he)
    have hc' : w (p - x + (x - p)) = w x := by
      rcases hd with hd | hd
      · rw [show p - x + (x - p) = x by omega]
      · exact Fin.ext (hm _ _ (w x).isLt hd)
    rcases lt_or_gt_of_ne hn with h | h
    · have heq : p + (p - x + (x - p)) = x := by omega
      exact hw p (p - x + (x - p)) hl (by omega) (by omega) (hc.trans hc'.symm)
        (by rw [heq, hc])
    · have heq : x + (p - x + (x - p)) = p := by omega
      exact hw x (p - x + (x - p)) hx (by omega) (by omega) hc'.symm
        (by rw [heq, hc])
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.1.2.2 (hm x _ (by omega) hb.2).symm

/-- A row has 10 bits for the site, 3 for the retained colour and
10 for each blocking site. A retained digit of 6 excludes all colours. -/
def checked (m x keep witnesses : ℕ) : Bool :=
  decide (1 ≤ x ∧ x ≤ 546) && (List.range 6).all fun d =>
    (d == keep) || blocks m x d ((witnesses >>> (10 * d)) % 1024)

theorem checked_sound (hw : SchurColoring 546 w) (hm : Known m w)
    {x keep witnesses : ℕ} (h : checked m x keep witnesses = true) :
    (w x).val = keep := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc := List.all_eq_true.mp h.2 _ (List.mem_range.mpr (w x).isLt)
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  exact hc.resolve_right (blocks_sound hw hm h.1.1 h.1.2)

/-- The low 73 bits encode one inference. On exhausting the rows,
pass the derived pins to the next check. A terminal contradiction
discharges the check. -/
def walk (m r : ℕ) (next : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if r == 0 then next m else
    let x := r % 1024
    let keep := (r >>> 10) % 8
    checked m x keep (r >>> 13) &&
      (if keep < 6 then walk (addPin m x keep) (r >>> 73) next fuel
       else keep == 6 && r >>> 73 == 0)

theorem walk_sound (hw : SchurColoring 546 w) (hm : Known m w)
    {r fuel : ℕ} {next : ℕ → Bool} (h : walk m r next fuel = true) :
    ∃ m', Known m' w ∧ next m' = true := by
  induction fuel generalizing m r with
  | zero => simp [walk] at h
  | succ n ih =>
    rw [walk] at h
    split at h
    · exact ⟨_, hm, h⟩
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hr⟩ := h
    have he := checked_sound hw hm hc
    rw [← he, ite_eq_left (w _).isLt] at hr
    exact ih (hm.addPin _) hr

def replay (m r : ℕ) : Bool := walk m r (fun _ => false) 547

theorem replay_sound (hw : SchurColoring 546 w) (hm : Known m w)
    {r : ℕ} (h : replay m r = true) : False := by
  unfold replay at h
  obtain ⟨_, _, hn⟩ := walk_sound hw hm h
  contradiction

/-- A refutation from a particular set of pins. At a boundary between
separately checked subtrees the full mask must match. -/
def Closed (m : ℕ) : Prop :=
  ∀ w : ℕ → Fin 6, SchurColoring 546 w → Known m w → False

/-- An internal node first derives pins and then tests all six colours
at one site. Leaves must end with a contradiction. -/
inductive Certificate where
  | cut (m : ℕ) (h : Closed m)
  | leaf (rows : ℕ)
  | split (rows x : ℕ) (a b c d e f : Certificate)

def verify (m : ℕ) : Certificate → Bool
  | .cut m' _ => m == m'
  | .leaf rows => replay m rows
  | .split rows x a b c d e f => walk m rows (fun m' =>
    verify (addPin m' x 0) a && verify (addPin m' x 1) b && verify (addPin m' x 2) c &&
    verify (addPin m' x 3) d && verify (addPin m' x 4) e && verify (addPin m' x 5) f) 547

theorem verify_sound (hw : SchurColoring 546 w) (hm : Known m w)
    {p : Certificate} (h : verify m p = true) : False := by
  induction p generalizing m with
  | cut m' hc =>
    rw [verify, beq_iff_eq] at h
    exact hc _ hw (h ▸ hm)
  | leaf rows => exact replay_sound hw hm h
  | split rows x a b c d e f iha ihb ihc ihd ihe ihf =>
    rw [verify] at h
    obtain ⟨m', hm', ht⟩ := walk_sound hw hm h
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩ := ht
    have hp := hm'.addPin x
    have possibilities : ∀ i : Fin 6, i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨
        i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by decide
    rcases possibilities (w x) with h | h | h | h | h | h <;> rw [h] at hp
    · exact iha hp ha
    · exact ihb hp hb
    · exact ihc hp hc
    · exact ihd hp hd
    · exact ihe hp he
    · exact ihf hp hf

theorem closed_of_verify {m : ℕ} (p : Certificate) (h : verify m p = true) :
    Closed m := fun _ hw hm => verify_sound hw hm h

theorem no_match {K : List ℕ} (hw : SchurColoring 546 w) {L : ℕ}
    {p : Certificate} (h : verify (pinMask (K.take L)) p = true) :
    ¬ Completes (K.take L) w := by
  intro hc
  exact verify_sound hw (known_pinMask hc) h

/-- Match certificates and patterns in order. A length mismatch fails. -/
def checkAll (L : ℕ) : List (List ℕ) → List Certificate → Bool
  | [], [] => true
  | K :: ks, p :: ps => verify (pinMask (K.take L)) p && checkAll L ks ps
  | _, _ => false

theorem checkAll_sound {L : ℕ} {ks : List (List ℕ)} {ps : List Certificate}
    (h : checkAll L ks ps = true) (hw : SchurColoring 546 w)
    {K : List ℕ} (hk : K ∈ ks) : ¬ Completes (K.take L) w := by
  induction ks generalizing ps with
  | nil => simp at hk
  | cons k ks ih =>
    cases ps with
    | nil => simp [checkAll] at h
    | cons p ps =>
      rw [checkAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hk with rfl | hm
      · exact no_match hw h.1
      · exact ih h.2 hm

/-! ### Counting necessary early changes -/

/-- Changed fixed sites, comparing the words in the same palette. -/
def edits (L : ℕ) (K : List ℕ) (w f : ℕ → Fin 6) : Finset ℕ :=
  (Finset.Icc 1 L).filter fun i => (K[i - 1]?).getD 6 < 6 ∧ w i ≠ f i

/-- The first component marks a subset of the prefix. The second
is a contradiction trace using only the fixed sites in this subset. -/
abbrev Cut := ℕ × ℕ

private def collect (p s : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is =>
    let d := (p >>> (3 * (i - 1))) % 8
    let m := collect p s is
    if s.testBit i && d < 6 then addPin m i d else m

private def sites (L : ℕ) := List.range' 1 L

private theorem in_sites {i L : ℕ} : i ∈ sites L ↔ i ∈ Finset.Icc 1 L := by
  rw [sites, List.mem_range', Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, he⟩
    omega
  · intro h
    exact ⟨i - 1, by omega, by omega⟩

variable {K : List ℕ} {L : ℕ} {f : ℕ → Fin 6}

private theorem collect_sound (hk : K ∈ cores) (hw : Completes (K.take L) w) (hl : L ≤ 545)
    {s : ℕ} (h : ∀ i ∈ edits L K w f, s.testBit i ≠ true)
    (xs : List ℕ) (hx : ∀ i ∈ xs, i ∈ Finset.Icc 1 L) :
    Known (collect (pack K) s xs) f := by
  induction xs with
  | nil =>
    intro i d _ hb
    simp [collect] at hb
  | cons i is ih =>
    have hm := ih (fun j hj => hx j (List.mem_cons_of_mem i hj))
    simp only [collect]
    split
    · rename_i ht
      rw [Bool.and_eq_true, decide_eq_true_eq] at ht
      have hi := hx i (List.mem_cons_self ..)
      obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hi
      have he := packed_fixed_digit hk ha (hb.trans hl)
      have hf : w i = f i := by
        by_contra hn
        exact h i (Finset.mem_filter.mpr ⟨hi, by simpa only [he, Option.getD_some] using ht.2,
          hn⟩) ht.1
      have he' : (K.take L)[i - 1]? = K[i - 1]? := by
        rw [List.getElem?_take, ite_eq_left (by omega)]
      have hc := hw i _ ha (hb.trans hl) (he'.trans he) ht.2
      rw [hf] at hc
      rw [← hc]
      exact hm.addPin _
    · exact hm

def validCut (p L : ℕ) (c : Cut) : Bool :=
  replay (collect p c.1 (sites L)) c.2

theorem cut_hit (hk : K ∈ cores) (hw : Completes (K.take L) w) (hf : SchurColoring 546 f)
    (hl : L ≤ 545) {c : Cut} (hc : validCut (pack K) L c = true) :
    ∃ i ∈ edits L K w f, c.1.testBit i = true := by
  by_contra! hn
  have hm := collect_sound hk hw hl (f := f) (s := c.1)
    (fun i hi he => by simpa [he] using hn i hi) (sites L) (fun _ hi => in_sites.mp hi)
  exact replay_sound hf hm hc

private def multiplicity (cs : List Cut) (i : ℕ) :=
  (cs.filter fun c => c.1.testBit i).length

private theorem charge (S : Finset ℕ) (cs : List Cut)
    (h : ∀ c ∈ cs, ∃ i ∈ S, c.1.testBit i = true) :
    cs.length ≤ ∑ i ∈ S, multiplicity cs i := by
  induction cs with
  | nil => simp [multiplicity]
  | cons c cs ih =>
    have hv := ih (fun d hd => h d (List.mem_cons_of_mem c hd))
    obtain ⟨x, hx, he⟩ := h c (List.mem_cons_self ..)
    have ht : 1 ≤ ∑ i ∈ S, if c.1.testBit i then 1 else (0 : ℕ) := by
      have ht := Finset.single_le_sum (s := S)
        (f := fun i => if c.1.testBit i then 1 else (0 : ℕ)) (fun _ _ => Nat.zero_le _) hx
      simpa [he] using ht
    have step (i : ℕ) : multiplicity (c :: cs) i =
        multiplicity cs i + if c.1.testBit i then 1 else 0 := by
      simp only [multiplicity, List.filter_cons]
      split <;> simp
    simp only [step, Finset.sum_add_distrib, List.length_cons]
    omega

/-- More than (n − 1) · b refuted supports with multiplicity at most b.
Every support meets the changed pins. Each change hits at most b supports. -/
def validFamily (K : List ℕ) (L n b : ℕ) (cs : List Cut) : Bool :=
  decide ((n - 1) * b < cs.length) &&
    (sites L).all (fun i => decide (multiplicity cs i ≤ b)) &&
    cs.all (validCut (pack K) L)

theorem validFamily_sound (hk : K ∈ cores) (hw : Completes (K.take L) w) (hf : SchurColoring 546 f)
    (hl : L ≤ 545) {n b : ℕ} {cs : List Cut} (h : validFamily K L n b cs = true) :
    n ≤ (edits L K w f).card := by
  simp only [validFamily, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hc, hm⟩, hv⟩ := h
  have hu : cs.length ≤ (edits L K w f).card * b := by
    refine (charge _ cs (fun c hmem => cut_hit hk hw hf hl (hv c hmem))).trans ?_
    calc
      _ ≤ ∑ _i ∈ edits L K w f, b := by
        apply Finset.sum_le_sum
        exact fun i hi => hm i (in_sites.mpr (Finset.mem_filter.mp hi).1)
      _ = _ := by simp
  by_contra! hn
  exact (Nat.not_lt_of_ge (hu.trans (Nat.mul_le_mul_right b (by omega)))) hc

/-- One family of supports for each pattern in the supplied list. -/
def families (L n : ℕ) : List (List ℕ) → List (ℕ × List Cut) → Bool
  | [], [] => true
  | K :: ks, (b, cs) :: rest => validFamily K L n b cs && families L n ks rest
  | _, _ => false

/-- Combine blocks checked separately to bound the memory for replay. -/
theorem families_append {n : ℕ} {ks js : List (List ℕ)} {fs gs : List (ℕ × List Cut)}
    (h : families L n ks fs = true) (h' : families L n js gs = true) :
    families L n (ks ++ js) (fs ++ gs) = true := by
  induction ks generalizing fs with
  | nil =>
    cases fs with
    | nil => exact h'
    | cons c fs => simp [families] at h
  | cons k ks ih =>
    cases fs with
    | nil => simp [families] at h
    | cons c fs =>
      rw [families, Bool.and_eq_true] at h
      rw [List.cons_append, List.cons_append, families, Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩

theorem families_sound {n : ℕ} {ks : List (List ℕ)} {fs : List (ℕ × List Cut)}
    (hl : L ≤ 545) (h : families L n ks fs = true)
    (hk : K ∈ cores) (hw : Completes (K.take L) w) (hf : SchurColoring 546 f) (hm : K ∈ ks) :
    n ≤ (edits L K w f).card := by
  induction ks generalizing fs with
  | nil => simp at hm
  | cons k ks ih =>
    cases fs with
    | nil => simp [families] at h
    | cons c fs =>
      rw [families, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | ht
      · exact validFamily_sound hk hw hf hl h.1
      · exact ih h.2 ht

/-- Restrict a source completion to the pins in its first L sites. -/
theorem completes_take (hw : Completes K w) (L : ℕ) : Completes (K.take L) w := by
  intro i d hi hi' he hd
  rw [List.getElem?_take] at he
  split at he
  · exact hw i d hi hi' he hd
  · contradiction

/-- An excluded prefix forces a change at a fixed site. -/
theorem one_of_misses_prefix (hw : Completes (K.take L) w) (hf : ¬ Completes (K.take L) f) :
    1 ≤ (edits L K w f).card := by
  apply Finset.card_pos.mpr
  by_contra hn
  apply hf
  intro i d hi hi' hx hd
  have hp := hw i d hi hi' hx hd
  rw [List.getElem?_take] at hx
  split at hx
  · rename_i hj
    have he : w i = f i := by
      by_contra h
      exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, by omega⟩,
        by simpa only [hx, Option.getD_some] using hd, h⟩⟩
    rw [← he]
    exact hp
  · contradiction

/-- Agreement at just the fixed sites preserves every counted change. -/
theorem subset_of_agree {g : ℕ → Fin 6} {N : ℕ} (h : L ≤ N)
    (ha : ∀ i, 1 ≤ i → i ≤ L → (K[i - 1]?).getD 6 < 6 → w i = g i) :
    edits L K w f ⊆ edits N K g f := by
  intro i hi
  obtain ⟨hs, hd, hn⟩ := Finset.mem_filter.mp hi
  obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hr.trans h⟩, hd,
    (ha i hl hr hd) ▸ hn⟩

end ClassicalSchur.Locked545.EarlyPins
