/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.SourceLosses545

/-!
# A limit on the loss obstruction

In the third locked pattern, four losses in each of colours 1, 2 and 4
leave a common blocked set colourable in 0, 3 and 5. This tests only the
loss obstruction. It gives no extension of the partial colouring.

Each outside colour has two masks. The first must include every surviving
pin, and every site in the second must lack a surviving blocker. By covering
the interval with the three second masks and three sum-free classes, we
certify a colouring on every candidate set in the obstruction.
-/

namespace ClassicalSchur.Locked545
namespace LossCeiling

/-- Check the surviving pins in one pass over the pattern, starting at site `i`. -/
private def scan (c : ℕ) (E : List ℕ) (p : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, d :: ds => (d != c || E.contains i || p.testBit i) && scan c E p (i + 1) ds

private theorem pin {c p i j : ℕ} {E K : List ℕ} (h : scan c E p i K = true)
    (hk : K[j]? = some c) (he : i + j ∉ E) : p.testBit (i + j) = true := by
  induction K generalizing i j with
  | nil => simp at hk
  | cons d ds ih =>
    simp only [scan, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst d
      simpa [show i ∉ E by simpa using he] using h.1
    | succ j =>
      rw [show i + j.succ = i + 1 + j by omega] at he ⊢
      exact ih h.2 (by simpa using hk) he

/-- If `i` is a pin, its sums with pins miss `u`. If it is in `u`, its
sums with pins and its double miss the pins. -/
private def avoids (p u : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 =>
    (!p.testBit (i + 1) || ((p <<< (i + 1)) &&& u) == 0) &&
    (!u.testBit (i + 1) ||
      (((p <<< (i + 1)) &&& p) == 0 && !p.testBit (i + 1 + (i + 1)))) &&
    avoids p u i

private theorem separates {p u n i : ℕ} (h : avoids p u n = true)
    (hi : 0 < i) (hin : i ≤ n) :
    (p.testBit i = true → (p <<< i) &&& u = 0) ∧
    (u.testBit i = true → (p <<< i) &&& p = 0 ∧ p.testBit (i + i) = false) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [avoids, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le hin with hlt | rfl
    · exact ih h.2 (by omega)
    constructor
    · intro hb
      simpa [hb] using h.1.1
    · intro hb
      simpa [hb] using h.1.2

private theorem no_sum {p u a b : ℕ} (h : (p <<< a) &&& u = 0)
    (hb : p.testBit b = true) (hs : u.testBit (a + b) = true) : False := by
  have ht := congrArg (fun m : ℕ => m.testBit (a + b)) h
  simp [Nat.testBit_and, Nat.testBit_shiftLeft, hb, hs] at ht

private theorem blocked {L E : List ℕ} {c : Fin 6} {p u x : ℕ} {B : Finset ℕ}
    (hp : scan c.val E p 1 L = true) (hu : avoids p u 546 = true)
    (h : FixedSourceBlocker L x c B) (hd : Disjoint B E.toFinset) :
    u.testBit x = false := by
  have hb (i : ℕ) (hi : i ∈ B) : p.testBit i = true := by
    obtain ⟨hI, hk⟩ := h.1 i hi
    have hi1 := (Finset.mem_Icc.mp hI).1
    have he : i ∉ E := by simpa using Finset.disjoint_left.mp hd hi
    have heq : 1 + (i - 1) = i := by omega
    simpa [heq] using pin hp hk (by rwa [heq])
  obtain ⟨a, b, ha, hbb, hab, hx, rfl⟩ := h.2
  cases ht : u.testBit x
  · rfl
  exfalso
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx | hx <;> subst x
  · have hh := (separates hu ha (by omega)).2 ht
    have hs := hb (a + b) (by simp; omega)
    by_cases he : b = a
    · subst b
      simp [hs] at hh
    exact no_sum hh.1 (hb b (by simp [he])) hs
  · have hh := (separates hu hbb (by omega)).2 ht
    have hs := hb (a + b) (by simp; omega)
    rw [Nat.add_comm] at hs
    by_cases he : a = b
    · subst a
      simp [hs] at hh
    exact no_sum hh.1 (hb a (by simp [he])) hs
  · have hpa := hb a (by simp; omega)
    have hpb := hb b (by simp; omega)
    exact no_sum ((separates hu ha (by omega)).1 hpa) hpb ht

private def K : List ℕ := cores[2]!

private def lost : Fin 6 → List ℕ := fun c =>
  if c = 1 then [66, 73, 480, 492]
  else if c = 2 then [92, 99, 165, 172]
  else if c = 4 then [14, 39, 87, 364]
  else []

/- Bit i denotes site i. Each pair gives the remaining pins and the
sites without a surviving blocker. The last three masks colour the rest. -/
private def pins1 : ℕ :=
  0x120040810064c88020600102040089120000000044080000440132640091220008100040800224480132640010000089100000080244880102040810200c9930040810224
private def free1 : ℕ :=
  0x122644891264c99132648912244c891224c891224489122244893264c891324489122244891224489132648911224489122444892244889122448932644c9932440891224
private def pins2 : ℕ :=
  0xc100000000000000102000408010204004181000a1400810200408001060c0050a1042850018304000810020408004080060c10010204000000020600000000000000418
private def free2 : ℕ :=
  0xc10204080102040c3870a142841020400e1c3850a1420c1820850a143870e1870e1042850a1c3860c1830020408114281060c1001020408a140830608102040081020418
private def pins4 : ℕ :=
  0x10608008b14000000008000002468001020000000001a300008100000000005080081000000000040800062c000000000204000b120000000000000014680008300000
private def free4 : ℕ :=
  0xb060c258b161100000880001264e94810202200005d3a7494081080000062850aca8508200000204080f162e46000023020411cb971000008800004a34688018304000
private def class0 : ℕ :=
  0x4091200000000204002448900000000306001020400004010285001020008102000102040810204284000080000810200183000000002458b0408100000000122448000
private def class3 : ℕ :=
  0x61000002400000080018000003800000800008400022800008600008200041000004100002400011000009000010800008c00006c00002400003300013000005a00002980
private def class5 : ℕ :=
  0x800810080000240800502140201000100004089100000000000002044880000000001020040800000102040801022444081020000000020400044880000000004000042

private theorem check1 : scan 1 (lost 1) pins1 1 K = true ∧ avoids pins1 free1 546 = true := by
  decide +kernel

private theorem check2 : scan 2 (lost 2) pins2 1 K = true ∧ avoids pins2 free2 546 = true := by
  decide +kernel

private theorem check4 : scan 4 (lost 4) pins4 1 K = true ∧ avoids pins4 free4 546 = true := by
  decide +kernel

private def R : Finset (Fin 6) := {0, 3, 5}

private def colour (x : ℕ) : Fin 6 :=
  if class0.testBit x then 0 else if class3.testBit x then 3 else 5

private def mask (c : Fin 6) : ℕ :=
  if c = 0 then class0 else if c = 3 then class3 else class5

private theorem safe (c : Fin 6) : avoids (mask c) (mask c) 546 = true := by
  unfold mask
  split
  · decide +kernel
  split <;> decide +kernel

private theorem covered {x : ℕ} (hx : x ∈ Finset.Icc 1 546)
    (h1 : free1.testBit x = false) (h2 : free2.testBit x = false)
    (h4 : free4.testBit x = false) : (mask (colour x)).testBit x = true := by
  have h : free1 ||| free2 ||| free4 ||| class0 ||| class3 ||| class5 =
      ((2 ^ 546 - 1) <<< 1 : ℕ) := by decide +kernel
  have ht := congrArg (fun m : ℕ => m.testBit x) h
  have hx' : ((2 ^ 546 - 1) <<< 1 : ℕ).testBit x = true := by
    simp only [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [Finset.mem_Icc] at hx
    omega
  simp only [Nat.testBit_or, h1, h2, h4, hx', Bool.false_or] at ht
  unfold colour
  split
  · assumption
  split
  · assumption
  rename_i h0 h3
  simpa [h0, h3, mask] using ht

end LossCeiling

open LossCeiling in
/-- Four losses per outside colour defeat the loss obstruction for core 3. -/
theorem not_lossObstruction_five_third : ¬ LossObstruction (cores[2]!) 5 := by
  intro h
  have hlt : ∀ c : Fin 6, (lost c).toFinset.card < 5 := by decide
  obtain ⟨S, hs, hbad, hB⟩ := h R (by decide) (fun c => (lost c).toFinset) (fun c _ => hlt c)
  have hm (x : ℕ) (hx : x ∈ S) : (mask (colour x)).testBit x = true := by
    obtain ⟨_, hb1, hd1⟩ := hB x hx 1 (by decide)
    obtain ⟨_, hb2, hd2⟩ := hB x hx 2 (by decide)
    obtain ⟨_, hb4, hd4⟩ := hB x hx 4 (by decide)
    exact covered (hs hx)
      (blocked (c := 1) check1.1 check1.2 hb1 hd1)
      (blocked (c := 2) check2.1 check2.2 hb2 hd2)
      (blocked (c := 4) check4.1 check4.2 hb4 hd4)
  apply hbad colour
  · intro x _
    unfold colour
    split
    · decide
    split <;> decide
  intro a b ha _ hab hsa hsb hsab he he'
  have hb := hm b hsb
  have hz := hm (a + b) hsab
  rw [← he] at hb
  rw [he'] at hz
  exact no_sum ((separates (safe (colour a)) ha (by omega)).1 (hm a hsa)) hb hz

/-- The family-wide source-loss obstruction cannot hold at threshold five. -/
theorem not_lossObstruction_five : ¬ ∀ K ∈ cores, LossObstruction K 5 := by
  intro h
  exact not_lossObstruction_five_third (h _ (by
    change cores[2] ∈ cores
    exact List.getElem_mem _))

/-- Any uniform threshold for this obstruction is at most four. -/
theorem loss_threshold_le_four {q : ℕ} (h : ∀ K ∈ cores, LossObstruction K q) :
    q ≤ 4 := by
  by_contra! hq
  exact not_lossObstruction_five fun K hk => (h K hk).mono (by omega)

end ClassicalSchur.Locked545
