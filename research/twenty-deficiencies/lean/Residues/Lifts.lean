/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Count
import Residues.Window

/-! A repeated matched colour on a fibre excludes that colour on
all three lifts of every difference between two such fibres. -/

namespace ClassicalSchur.Residues

abbrev Colour := Fin 6
abbrev Word := Nat → Colour

def matched (w : Word) (c : Colour) (n : Nat) : Prop :=
  w n = c ∧ w (546-n) = c

def two (P Q T : Prop) : Prop := (P ∧ Q) ∨ (P ∧ T) ∨ (Q ∧ T)

def good (w : Word) (c : Colour) (x : R) : Prop :=
  x ≠ 0 ∧ two (matched w c x.val) (matched w c (x.val+182)) (matched w c (x.val+364))

def deficient (w : Word) (n : Nat) : Prop := ¬∃ c, good w c (res n)

def avoids (w : Word) (c : Colour) (S : Family) : Prop :=
  ∀ x y, S x → S y → ∀ t, 0 < t → t ≤ 546 → res t + x = y → w t ≠ c

private theorem align {P Q T U V W : Prop} (a : two P Q T) (b : two U V W) :
    (P ∧ U) ∨ (Q ∧ V) ∨ (T ∧ W) := by
  unfold two at *
  grind

private theorem rotate {P Q T : Prop} (h : two P Q T) : two Q T P := by
  unfold two at *
  grind

theorem unique {w : Word} {x : R} {c d : Colour} (u : good w c x) (v : good w d x) :
    c = d := by
  rcases align u.2 v.2 with ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩ <;> exact h.1.symm.trans g.1

theorem positive {x : R} (nz : x ≠ 0) : 0 < x.val :=
  Nat.pos_of_ne_zero (fun e => nz (Fin.ext e))

theorem good_neg {w : Word} {x : R} {c : Colour} (g : good w c x) :
    good w c (-x) := by
  have hn := positive g.1
  have e : (-x).val = 182 - x.val := by
    change (182-x.val)%182 = _
    omega
  have flip {n : Nat} (b : n ≤ 546) (h : matched w c n) : matched w c (546-n) := by
    unfold matched at *
    rw [show 546 - (546-n) = n by omega]
    exact And.symm h
  refine ⟨fun z => ?_, ?_⟩
  · rw [z, Fin.val_zero] at e
    omega
  rw [show (-x).val+364 = 546-x.val by omega,
      show (-x).val+182 = 546-(x.val+182) by omega, show (-x).val = 546-(x.val+364) by omega]
  rcases g.2 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact .inr (.inr ⟨flip (by omega) b, flip (by omega) a⟩)
  · exact .inr (.inl ⟨flip (by omega) b, flip (by omega) a⟩)
  · exact .inl ⟨flip (by omega) b, flip (by omega) a⟩

private theorem forbid {w : Word} {c : Colour} (pr : Proper 546 w)
    {x y t : Nat} (hx : 0 < x ∧ x < 546) (hy : 0 < y ∧ y < 546)
    (ht : 0 < t) (kt : t ≤ 546) (a : matched w c x) (b : matched w c y)
    (e : x+t = y ∨ x+t = y+546) : w t ≠ c := by
  intro bad
  rcases e with e|e
  · apply pr x t hx.1 ht (by omega) (a.1.trans bad.symm)
    rw [e, a.1, b.1]
  · apply pr (546-x) y (by omega) hy.1 (by omega) (a.2.trans b.1.symm)
    rw [show 546-x+y = t by omega, a.2, bad]

theorem good_avoids {w : Word} (pr : Proper 546 w) (c : Colour) :
    avoids w c (good w c) := by
  intro x y gx gy t ht kt e
  have px := positive gx.1
  have py := positive gy.1
  have eq := congrArg Fin.val e
  change (t%182+x.val)%182 = y.val at eq
  have cases : x.val+t = y.val ∨ x.val+t = y.val+546 ∨
      x.val+t = y.val+182 ∨ x.val+t = y.val+364 := by omega
  rcases cases with h|h|h|h
  · rcases align gx.2 gy.2 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
      exact forbid pr (by omega) (by omega) ht kt a b (by omega)
  · rcases align gx.2 gy.2 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
      exact forbid pr (by omega) (by omega) ht kt a b (by omega)
  · rcases align gx.2 (rotate gy.2) with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
      exact forbid pr (by omega) (by omega) ht kt a b (by omega)
  · rcases align gx.2 (rotate (rotate gy.2)) with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
      exact forbid pr (by omega) (by omega) ht kt a b (by omega)

theorem avoids.shifted {w : Word} {c : Colour} {S : Family} (h : avoids w c S) (s : R) :
    avoids w c (shift S s) := by
  intro x y hx hy t ht kt e
  exact h (x+s) (y+s) hx hy t ht kt (by rw [← plus_assoc,e])

theorem avoids.sub {w : Word} {c : Colour} {S T : Family} (h : avoids w c S)
    (inc : ∀ x, T x → S x) : avoids w c T := by
  intro x y hx hy
  exact h x y (inc x hx) (inc y hy)

theorem good_outer {w : Word} {c : Colour} {x : R} (pr : Proper 546 w)
    (g : good w c x) : w 182 ≠ c ∧ w 364 ≠ c ∧ w 546 ≠ c := by
  have h := good_avoids pr c x x g g
  refine ⟨h 182 (by decide) (by decide) ?_, h 364 (by decide) (by decide) ?_,
    h 546 (by decide) (by decide) ?_⟩ <;> exact Fin.zero_add x

theorem good_free {w : Word} (pr : Proper 546 w) (c : Colour) :
    ∀ s, good w c s → ∀ x, good w c x → ¬shift (good w c) s x := by
  intro s gs x gx h
  have pos := positive gs.1
  have a (n : Nat) (hn : 0 < n) (kn : n ≤ 546) (eq : res n = s) : w n ≠ c :=
    good_avoids pr c x (x+s) gx h n hn kn (by rw [eq,plus_comm])
  have z := a s.val (by omega) (by omega) (res_val s)
  have v := a (s.val+182) (by omega) (by omega) (by
    apply Fin.ext; change (s.val+182)%182 = s.val; omega)
  rcases gs.2 with ⟨u,_⟩ | ⟨u,_⟩ | ⟨u,_⟩
  · exact z u.1
  · exact z u.1
  · exact v u.1


noncomputable section

/-- Sort the first k residues, then repeat them every 182 places. -/
private def spread (S : Family) (k i : Nat) : Nat :=
  ((points S)[i%k]?).getD 0 + 182*(i/k)

private theorem rows {S : Family} {k : Nat} (hk : 0 < k) (hn : k ≤ size S) :
    (∀ i j, i < j → spread S k i < spread S k j) ∧
    (∀ i, spread S k (i+3*k) = spread S k i + 546) ∧
    (∀ i, S (res (spread S k i))) := by
  have len (i : Nat) : i%k < (points S).length :=
    Nat.lt_of_lt_of_le (Nat.mod_lt i hk) (by rw [points_length]; exact hn)
  have idx (i : Nat) : spread S k i = (points S)[i%k]'(len i) + 182*(i/k) := by
    simp [spread, List.getElem?_eq_getElem (len i)]
  have mem (i : Nat) : (points S)[i%k]'(len i) < 182 ∧
      S (res ((points S)[i%k]'(len i))) := by
    have m := List.getElem_mem (len i)
    simp only [points, List.mem_filter, List.mem_range, decide_eq_true_eq] at m
    exact m
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    rw [idx i, idx j]
    have a := (mem i).1
    have b := (mem j).1
    have cmp : i/k ≤ j/k := Nat.div_le_div_right (Nat.le_of_lt h)
    rcases Nat.eq_or_lt_of_le cmp with e|e
    · have r : i%k < j%k := by
        have m := Nat.mod_add_div i k
        rw [e] at m
        have := Nat.mod_add_div j k
        omega
      have ord : (points S).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
      have := List.pairwise_iff_getElem.mp ord _ _ (len i) (len j) r
      omega
    · omega
  · intro i
    unfold spread
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right i 3 hk]
    omega
  · intro i
    rw [idx i]
    have e (u v : Nat) : res (u + 182*v) = res u := by
      apply Fin.ext
      exact Nat.add_mul_mod_self_left u 182 v
    rw [e]
    exact (mem i).2

private theorem step_colour {w : Word} {S : Family} {c : Colour} (av : avoids w c S)
    {x : Nat → Nat} {m : Nat} (mono : ∀ i j, i < j → x i < x j)
    (per : ∀ i, x (i+m) = x i + 546) (mem : ∀ i, S (res (x i)))
    {i j : Nat} (lo : i < j) (hi : j ≤ i+m) : w (x j - x i) ≠ c := by
  have a := mono _ _ lo
  have b : x j ≤ x i + 546 := by
    rw [← per i]
    rcases Nat.eq_or_lt_of_le hi with e|l
    · simp [e]
    · exact Nat.le_of_lt (mono _ _ l)
  apply av _ _ (mem i) (mem j) _ (by omega) (by omega)
  apply Fin.ext
  change ((x j-x i)%182 + x i%182)%182 = x j%182
  omega

/-- Four excluded colours leave at most one residue. -/
theorem two_left {w : Word} {S : Family} {a b c d : Colour}
    (pr : Proper 546 w) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (u : avoids w a S) (v : avoids w b S) (z : avoids w c S)
    (t : avoids w d S) : size S ≤ 1 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨mono, per, mem⟩ := rows (S:=S) (k:=2) (by decide) (by omega)
  let P := ((List.finRange 6).erase a).erase b
  have allm (i : Colour) : i ∈ List.finRange 6 := by simp
  have bm : b ∈ (List.finRange 6).erase a := (List.mem_erase_of_ne ab.symm).mpr (allm b)
  have cm : c ∈ P := (List.mem_erase_of_ne bc.symm).mpr
    ((List.mem_erase_of_ne ac.symm).mpr (allm c))
  have dm : d ∈ P.erase c := (List.mem_erase_of_ne cd.symm).mpr
    ((List.mem_erase_of_ne bd.symm).mpr ((List.mem_erase_of_ne ad.symm).mpr (allm d)))
  have hp : ((P.erase c).erase d).length = 2 := by
    rw [List.length_erase_of_mem dm,List.length_erase_of_mem cm]
    unfold P
    rw [List.length_erase_of_mem bm,List.length_erase_of_mem (allm a)]
    rfl
  apply noSix mono per pr hp
  intro i j lo hi
  exact (List.mem_erase_of_ne (step_colour t mono per mem lo hi)).mpr
    ((List.mem_erase_of_ne (step_colour z mono per mem lo hi)).mpr
      ((List.mem_erase_of_ne (step_colour v mono per mem lo hi)).mpr
        ((List.mem_erase_of_ne (step_colour u mono per mem lo hi)).mpr (allm _))))

/-- Any three excluded colours leave at most four residues. -/
theorem three_left {w : Word} {S : Family} {a b c : Colour}
    (pr : Proper 546 w) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : avoids w a S) (v : avoids w b S) (z : avoids w c S) : size S ≤ 4 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨mono, per, mem⟩ := rows (S:=S) (k:=5) (by decide) (by omega)
  let P := ((List.finRange 6).erase a).erase b
  have allm (d : Colour) : d ∈ List.finRange 6 := by simp
  have bm : b ∈ (List.finRange 6).erase a := (List.mem_erase_of_ne ab.symm).mpr (allm b)
  have cm : c ∈ P := (List.mem_erase_of_ne bc.symm).mpr
    ((List.mem_erase_of_ne ac.symm).mpr (allm c))
  have hp : (P.erase c).length = 3 := by
    rw [List.length_erase_of_mem cm]
    unfold P
    rw [List.length_erase_of_mem bm, List.length_erase_of_mem (allm a)]
    rfl
  apply noFifteen mono per pr hp
  intro i j lo hi
  exact (List.mem_erase_of_ne (step_colour z mono per mem lo hi)).mpr
    ((List.mem_erase_of_ne (step_colour v mono per mem lo hi)).mpr
      ((List.mem_erase_of_ne (step_colour u mono per mem lo hi)).mpr (allm _)))

/-- Two excluded colours leave at most twenty-one residues. -/
theorem four_left {w : Word} {S : Family} {a b : Colour}
    (pr : Proper 546 w) (ab : a ≠ b)
    (u : avoids w a S) (v : avoids w b S) : size S ≤ 21 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨mono, per, mem⟩ := rows (S:=S) (k:=22) (by decide) (by omega)
  have allm (d : Colour) : d ∈ List.finRange 6 := by simp
  have bm : b ∈ (List.finRange 6).erase a := (List.mem_erase_of_ne ab.symm).mpr (allm b)
  have hp : (((List.finRange 6).erase a).erase b).length = 4 := by
    rw [List.length_erase_of_mem bm, List.length_erase_of_mem (allm a)]
    rfl
  apply noSixtySix mono per pr hp
  intro i j lo hi
  exact (List.mem_erase_of_ne (step_colour v mono per mem lo hi)).mpr
    ((List.mem_erase_of_ne (step_colour u mono per mem lo hi)).mpr (allm _))

end


end ClassicalSchur.Residues
