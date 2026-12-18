/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Std

/-!
# Coverage of the obstruction matrix at 546

The nine rows are those in `research/obstruction-closure-matrix/README.md`.
Coverage and uniqueness apply to every word, including words without a split
at 182. The final theorem takes the exclusions as hypotheses.
-/

namespace ClassicalSchur.ObstructionClosure546

/-- Same definition as `ClassicalSchur.MixedPair546.mixedLabels`. -/
def mixedLabels (c : Nat → Fin 6) : List Nat :=
  (List.range' 1 272).filter fun s => decide (c s ≠ c (546-s))

theorem mem_mixedLabels {c : Nat → Fin 6} {s : Nat} :
    s ∈ mixedLabels c ↔ 1 ≤ s ∧ s ≤ 272 ∧ c s ≠ c (546-s) := by
  rw [mixedLabels, List.mem_filter, List.mem_range', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, he⟩, hm⟩
    exact ⟨by omega, by omega, hm⟩
  · rintro ⟨lo, hi, hm⟩
    exact ⟨⟨s-1, by omega, by omega⟩, hm⟩

theorem mixedLabels_length_le (c : Nat → Fin 6) :
    (mixedLabels c).length ≤ 272 := by
  unfold mixedLabels
  simpa only [List.length_range'] using
    List.length_filter_le (fun s => decide (c s ≠ c (546-s))) (List.range' 1 272)

abbrev Triple := Nat × Nat × Nat

/-- Same triples in the same order as `ClassicalSchur.Reflection546.possible18`. -/
def possible18 : List Triple := [
  (13,130,234), (14,196,231), (26,130,195), (26,156,208), (26,156,221),
  (26,195,208), (39,104,260), (39,208,260), (52,117,130), (52,117,260),
  (52,130,234), (52,195,208), (56,105,238), (56,231,238), (65,78,104),
  (65,234,247), (78,104,260), (78,247,260)]

/-- Insert 182 into the increasing list of the three extra splits. -/
def support (t : Triple) : List Nat :=
  let (a,b,d) := t
  if 182 < a then [182,a,b,d]
  else if 182 < b then [a,182,b,d]
  else if 182 < d then [a,b,182,d]
  else [a,b,d,182]

inductive Group where
  | initial13
  | sevenPair
  | sevenLast
  | signature905
  | otherSignatures
  deriving DecidableEq

def extras : Group → List Triple
  | .initial13 => [
      (13,130,234), (26,130,195), (26,156,208), (26,156,221),
      (39,104,260), (39,208,260), (52,117,130), (52,117,260),
      (52,130,234), (52,195,208), (65,78,104), (78,104,260), (78,247,260)]
  | .sevenPair => [(14,196,231), (56,105,238)]
  | .sevenLast => [(56,231,238)]
  | .signature905 => [(65,234,247)]
  | .otherSignatures => [(26,195,208)]

def supports (g : Group) : List (List Nat) := (extras g).map support

theorem support_checks :
    possible18.length = 18 ∧ possible18.Nodup ∧
    (possible18.map support).Nodup ∧
    (∀ t ∈ possible18, (support t).length = 4 ∧
      (support t).Pairwise (· < ·) ∧
      ∀ s ∈ support t, 1 ≤ s ∧ s ≤ 272) := by
  decide

theorem group_sizes :
    (extras .initial13).length = 13 ∧ (extras .sevenPair).length = 2 ∧
    (extras .sevenLast).length = 1 ∧ (extras .signature905).length = 1 ∧
    (extras .otherSignatures).length = 1 := by
  decide

theorem group_checks (g : Group) :
    (extras g).Nodup ∧ (supports g).Nodup ∧
    (∀ t ∈ extras g, t ∈ possible18) := by
  cases g <;> decide

theorem groups_disjoint (g h : Group) :
    ∀ l ∈ supports g, l ∈ supports h → g = h := by
  cases g <;> cases h <;> decide

theorem mem_possible18_iff (t : Triple) :
    t ∈ possible18 ↔ ∃ g, t ∈ extras g := by
  constructor
  · have partition : ∀ u ∈ possible18,
        u ∈ (extras .initial13 ++ (extras .sevenPair ++ (extras .sevenLast ++
          (extras .signature905 ++ extras .otherSignatures)))) := by decide
    intro ht
    have h := partition t ht
    simp only [List.mem_append] at h
    rcases h with h | h | h | h | h
    · exact ⟨.initial13, h⟩
    · exact ⟨.sevenPair, h⟩
    · exact ⟨.sevenLast, h⟩
    · exact ⟨.signature905, h⟩
    · exact ⟨.otherSignatures, h⟩
  · rintro ⟨g, hg⟩
    exact (group_checks g).2.2 t hg

theorem mem_supports_iff (l : List Nat) :
    l ∈ possible18.map support ↔ ∃ g, l ∈ supports g := by
  constructor
  · intro hl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    obtain ⟨g, hg⟩ := (mem_possible18_iff t).mp ht
    exact ⟨g, List.mem_map.mpr ⟨t, hg, rfl⟩⟩
  · rintro ⟨g, hl⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    exact List.mem_map.mpr ⟨t, (mem_possible18_iff t).mpr ⟨g, ht⟩, rfl⟩

/-- The five values of `listed` give the five middle rows of the matrix. -/
inductive Row where
  | atMostThree
  | outside18
  | listed (g : Group)
  | exactlyFive
  | sixTo272
  deriving DecidableEq

def rows : List Row := [
  .atMostThree, .outside18, .listed .initial13, .listed .sevenPair,
  .listed .sevenLast, .listed .signature905, .listed .otherSignatures,
  .exactlyFive, .sixTo272]

theorem row_count : rows.length = 9 ∧ rows.Nodup := by decide

theorem mem_rows (r : Row) : r ∈ rows := by
  cases r with
  | listed g => cases g <;> decide
  | _ => decide

/-- The four-split rows compare the complete ordered list of actual splits. -/
def Matches (l : List Nat) : Row → Prop
  | .atMostThree => l.length ≤ 3
  | .outside18 => l.length = 4 ∧ l ∉ possible18.map support
  | .listed g => l.length = 4 ∧ l ∈ supports g
  | .exactlyFive => l.length = 5
  | .sixTo272 => 6 ≤ l.length ∧ l.length ≤ 272

def InRow (c : Nat → Fin 6) (r : Row) : Prop := Matches (mixedLabels c) r

private theorem cover_list (l : List Nat) (bound : l.length ≤ 272) :
    ∃ r, Matches l r := by
  by_cases small : l.length ≤ 3
  · exact ⟨.atMostThree, small⟩
  by_cases four : l.length = 4
  · by_cases known : l ∈ possible18.map support
    · obtain ⟨g, hg⟩ := (mem_supports_iff l).mp known
      exact ⟨.listed g, four, hg⟩
    · exact ⟨.outside18, four, known⟩
  by_cases five : l.length = 5
  · exact ⟨.exactlyFive, five⟩
  exact ⟨.sixTo272, by omega, bound⟩

private theorem unique_list {l : List Nat} {r s : Row}
    (hr : Matches l r) (hs : Matches l s) : r = s := by
  cases r <;> cases s <;> simp only [Matches] at hr hs
  all_goals
    first
    | rfl
    | exact congrArg Row.listed (groups_disjoint _ _ l hr.2 hs.2)
    | exact False.elim (hr.2 ((mem_supports_iff l).mpr ⟨_, hs.2⟩))
    | exact False.elim (hs.2 ((mem_supports_iff l).mpr ⟨_, hr.2⟩))
    | omega

theorem coverage (c : Nat → Fin 6) : ∃ r, InRow c r :=
  cover_list _ (mixedLabels_length_le c)

theorem disjoint {c : Nat → Fin 6} {r s : Row}
    (hr : InRow c r) (hs : InRow c s) : r = s :=
  unique_list hr hs

theorem unique_row (c : Nat → Fin 6) :
    ∃ r ∈ rows, InRow c r ∧ ∀ s, InRow c s → s = r := by
  obtain ⟨r, hr⟩ := coverage c
  exact ⟨r, mem_rows r, hr, fun _ hs => disjoint hs hr⟩

/-- Specialization of `ClassicalSchur.MixedPairCore.Proper` at length 546. -/
def Proper (c : Nat → Fin 6) : Prop :=
  ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (c x = c y ∧ c y = c (x+y))

/-- Each premise rules out one matrix row for every proper word. -/
theorem no_proper_of_row_exclusions
    (exclude : ∀ r ∈ rows, ∀ c, Proper c → InRow c r → False) :
    ∀ c, ¬ Proper c := by
  intro c hc
  obtain ⟨r, hr, hin, _⟩ := unique_row c
  exact exclude r hr c hc hin

/-- Position `n` has word index `n-1`. The value outside 1 through 546 is unused. -/
def extendWord (w : Fin 546 → Fin 6) (n : Nat) : Fin 6 :=
  if h : 1 ≤ n ∧ n ≤ 546 then w ⟨n-1, by omega⟩ else 0

theorem extendWord_at (w : Fin 546 → Fin 6) (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 546) :
    extendWord w n = w ⟨n-1, by omega⟩ := by
  rw [extendWord, dite_eq_left ⟨lo, hi⟩]

/-- The label `i+1` compares word indices `i` and `544-i`. The midpoint
and the final letter do not participate in these 272 comparisons. -/
theorem mem_word_mixedLabels (w : Fin 546 → Fin 6) (s : Nat) :
    s ∈ mixedLabels (extendWord w) ↔
      ∃ i : Fin 272, s = i.val + 1 ∧
        w ⟨i.val, by omega⟩ ≠ w ⟨544 - i.val, by omega⟩ := by
  rw [mem_mixedLabels]
  constructor
  · rintro ⟨lo, hi, h⟩
    rw [extendWord_at w s lo (by omega),
        extendWord_at w (546-s) (by omega) (by omega)] at h
    refine ⟨⟨s-1, by omega⟩, by change s = s-1+1; omega, ?_⟩
    have he : (⟨546-s-1, by omega⟩ : Fin 546) = ⟨544-(s-1), by omega⟩ :=
      Fin.ext (show 546-s-1 = 544-(s-1) by omega)
    rw [he] at h
    exact h
  · rintro ⟨i, rfl, h⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [extendWord_at w (i.val+1) (by omega) (by omega),
        extendWord_at w (546-(i.val+1)) (by omega) (by omega)]
    have he : (⟨546-(i.val+1)-1, by omega⟩ : Fin 546) = ⟨544-i.val, by omega⟩ :=
      Fin.ext (show 546-(i.val+1)-1 = 544-i.val by omega)
    rw [he]
    exact h

/-- Every finite word has a unique matrix row for its ordered split list. -/
theorem unique_word_row (w : Fin 546 → Fin 6) :
    let l := mixedLabels (extendWord w)
    ∃ r ∈ rows, Matches l r ∧ ∀ s, Matches l s → s = r :=
  unique_row (extendWord w)

/-- Zero-based indices for a Schur triple satisfy `i+j+1 = k` in ℕ. -/
def ProperWord {n : Nat} (w : Fin n → Fin 6) : Prop :=
  ∀ i j k : Fin n, i.val + j.val + 1 = k.val → ¬ (w i = w j ∧ w j = w k)

theorem proper_extendWord (w : Fin 546 → Fin 6) :
    Proper (extendWord w) ↔ ProperWord w := by
  constructor
  · intro h i j k hk
    have ht := h (i.val+1) (j.val+1) (by omega) (by omega) (by omega)
    rw [show i.val+1+(j.val+1) = k.val+1 by omega,
        extendWord_at w (i.val+1) (by omega) (by omega),
        extendWord_at w (j.val+1) (by omega) (by omega),
        extendWord_at w (k.val+1) (by omega) (by omega)] at ht
    exact ht
  · intro h x y hx hy hxy
    rw [extendWord_at w x hx (by omega), extendWord_at w y hy (by omega),
        extendWord_at w (x+y) (by omega) hxy]
    exact h _ _ _ (show x-1 + (y-1) + 1 = x+y-1 by omega)

theorem no_proper_word_of_row_exclusions
    (exclude : ∀ r ∈ rows, ∀ c, Proper c → InRow c r → False) :
    ∀ w : Fin 546 → Fin 6, ¬ ProperWord w := by
  intro w hw
  exact no_proper_of_row_exclusions exclude (extendWord w) ((proper_extendWord w).mpr hw)

/-- Read the first 546 positions without renumbering the word indices. -/
def first546 {n : Nat} (hn : 546 ≤ n) (w : Fin n → Fin 6) (i : Fin 546) : Fin 6 :=
  w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩

/-- Even for longer words the reflected pairs sum to 546 in one-based positions. -/
theorem mem_first546_mixedLabels {n : Nat} (hn : 546 ≤ n) (w : Fin n → Fin 6) (s : Nat) :
    s ∈ mixedLabels (extendWord (first546 hn w)) ↔
      ∃ i : Fin 272, s = i.val + 1 ∧
        w ⟨i.val, by omega⟩ ≠ w ⟨544 - i.val, by omega⟩ :=
  mem_word_mixedLabels (first546 hn w) s

theorem unique_first546_row {n : Nat} (hn : 546 ≤ n) (w : Fin n → Fin 6) :
    let l := mixedLabels (extendWord (first546 hn w))
    ∃ r ∈ rows, Matches l r ∧ ∀ s, Matches l s → s = r :=
  unique_word_row (first546 hn w)

theorem proper_first546 {n : Nat} (hn : 546 ≤ n) {w : Fin n → Fin 6}
    (hw : ProperWord w) : ProperWord (first546 hn w) := by
  intro i j k h
  exact hw ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩
    ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩ h

/-- Excluding all nine rows at 546 also rules out every longer proper word. -/
theorem no_proper_long_word_of_row_exclusions
    (exclude : ∀ r ∈ rows, ∀ c, Proper c → InRow c r → False)
    {n : Nat} (hn : 546 ≤ n) (w : Fin n → Fin 6) : ¬ ProperWord w := by
  intro hw
  obtain ⟨r, hr, hin, _⟩ := unique_first546_row hn w
  exact exclude r hr (extendWord (first546 hn w))
    ((proper_extendWord _).mpr (proper_first546 hn hw)) hin

end ClassicalSchur.ObstructionClosure546
