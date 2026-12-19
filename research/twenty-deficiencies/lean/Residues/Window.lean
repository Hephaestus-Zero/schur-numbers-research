/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Std

/-! A cyclic set of fifteen points cannot have all its directed distances
and the period covered by three sum-free colours.  No external Ramsey
bound or SAT certificate is used. -/

namespace ClassicalSchur.Residues

variable {α : Type} [DecidableEq α]

def Proper (M : Nat) (w : Nat → α) : Prop :=
  ∀ a b, 0 < a → 0 < b → a+b ≤ M → w a = w b → w a ≠ w (a+b)

private def free (E : Nat → Nat → α) (V : List Nat) :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c →
    E a b = E a c → E a b ≠ E b c

private def uses (E : Nat → Nat → α) (V : List Nat) (P : List α) :=
  ∀ a ∈ V, ∀ b ∈ V, a ≠ b → E a b ∈ P

private def cls (f : Nat → α) (d : α) (v : List Nat) :=
  v.filter fun x => decide (f x = d)

private def rest (f : Nat → α) (d : α) (v : List Nat) :=
  v.filter fun x => decide (f x ≠ d)

private theorem split (f : Nat → α) (d : α) (v : List Nat) :
    (cls f d v).length + (rest f d v).length = v.length := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    simp [cls, rest] at ih
    unfold cls rest
    by_cases e : f x = d <;> simp [e] <;> omega

private theorem total (f : Nat → α) (P : List α) (V : List Nat) (n : Nat)
    (h : ∀ x ∈ V, f x ∈ P)
    (hd : ∀ c ∈ P, (cls f c V).length ≤ n) :
    V.length ≤ P.length * n := by
  induction P generalizing V with
  | nil =>
    cases V with
    | nil => simp
    | cons v V => simpa using h v (by simp)
  | cons c P ih =>
    have h₁ := hd c (by simp)
    have h₂ : (rest f c V).length ≤ P.length * n := by
      apply ih
      · intro x hx
        simp only [rest, List.mem_filter, decide_eq_true_eq] at hx
        exact (List.mem_cons.mp (h x hx.1)).resolve_left hx.2
      · intro d hd'
        have hs : (cls f d (rest f c V)).Sublist (cls f d V) :=
          List.Sublist.filter _ List.filter_sublist
        exact Nat.le_trans hs.length_le (hd d (List.mem_cons_of_mem _ hd'))
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    have := split f c V
    omega

private def bound : Nat → Nat
  | 0 => 1
  | k+1 => 1 + (k+1) * bound k

private theorem smaller {E : Nat → Nat → α} {V : List Nat} {P : List α} {a : Nat}
    (h : free E (a :: V)) (u : uses E (a :: V) P)
    (nd : (a :: V).Nodup) (d : α) :
    let W := cls (E a) d V
    W.Nodup ∧ free E W ∧ uses E W (P.erase d) := by
  have dn := List.nodup_cons.mp nd
  have sub (x : Nat) (hx : x ∈ cls (E a) d V) :
      x ∈ a :: V ∧ a ≠ x ∧ E a x = d := by
    simp only [cls, List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨List.mem_cons_of_mem _ hx.1, fun e => dn.1 (e.symm ▸ hx.1), hx.2⟩
  refine ⟨List.filter_sublist.nodup dn.2, ?_, ?_⟩
  · intro x hx y hy z hz
    exact h x (sub x hx).1 y (sub y hy).1 z (sub z hz).1
  · intro x hx y hy xy
    obtain ⟨mx, ax, dx⟩ := sub x hx
    obtain ⟨my, ay, dy⟩ := sub y hy
    have ne : E x y ≠ d := by
      intro r
      exact h a (by simp) x mx y my ax ay xy (dx.trans dy.symm) (dx.trans r.symm)
    exact (List.mem_erase_of_ne ne).mpr (u x mx y my xy)

private theorem ramsey (k : Nat) (E : Nat → Nat → α) (V : List Nat) (P : List α)
    (hk : P.length = k) (nd : V.Nodup) (h : free E V) (u : uses E V P) :
    V.length ≤ bound k := by
  induction k generalizing V P with
  | zero =>
    simp only [bound]
    cases V with
    | nil => simp
    | cons a V =>
      cases V with
      | nil => simp
      | cons b V =>
        have ne : a ≠ b := by
          intro e
          exact (List.nodup_cons.mp nd).1 (by simp [e])
        have t := u a (by simp) b (by simp) ne
        have := List.length_pos_of_mem t
        omega
  | succ k ih =>
    cases V with
    | nil => simp
    | cons a V =>
      have hd (c : α) (hc : c ∈ P) : (cls (E a) c V).length ≤ bound k := by
        obtain ⟨hn, hf, hu⟩ := smaller h u nd c
        exact ih _ _ (by rw [List.length_erase_of_mem hc, hk]; omega) hn hf hu
      have hc (x : Nat) (hx : x ∈ V) : E a x ∈ P :=
        u a (by simp) x (by simp [hx]) (fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hx))
      have l := total (E a) P V _ hc hd
      rw [hk] at l
      rw [List.length_cons, bound]
      omega

private theorem five {E : Nat → Nat → α} {V : List Nat} {P : List α} {a : Nat}
    (hp : P.length = 3) (hv : V.length = 15)
    (nd : (a :: V).Nodup) (h : free E (a :: V)) (u : uses E (a :: V) P)
    (d : α) (hd : d ∈ P) :
    (cls (E a) d V).length = 5 := by
  have le (c : α) (hc : c ∈ P) : (cls (E a) c V).length ≤ 5 := by
    obtain ⟨hn, hf, hu⟩ := smaller h u nd c
    exact ramsey 2 E _ _ (by rw [List.length_erase_of_mem hc, hp]) hn hf hu
  have lo : (rest (E a) d V).length ≤ (P.erase d).length * 5 := by
    apply total (E a)
    · intro x hx
      simp only [rest, List.mem_filter, decide_eq_true_eq] at hx
      apply (List.mem_erase_of_ne hx.2).mpr
      apply u a (by simp) x (by simp [hx.1])
      exact fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hx.1)
    · intro c hc
      have hs : (cls (E a) c (rest (E a) d V)).Sublist (cls (E a) c V) :=
        List.Sublist.filter _ List.filter_sublist
      exact Nat.le_trans hs.length_le (le c (List.mem_of_mem_erase hc))
  rw [List.length_erase_of_mem hd, hp] at lo
  have := split (E a) d V
  have := le d hd
  omega


private def gap (x : Nat → Nat) (a b : Nat) :=
  x a - x b + (x b - x a)

private theorem gap_eq {x : Nat → Nat} (mono : ∀ i j, i < j → x i < x j)
    {a b : Nat} (h : a < b) : gap x a b = x b - x a := by
  have := mono _ _ h
  unfold gap
  omega

private theorem gap_comm (x : Nat → Nat) (a b : Nat) : gap x a b = gap x b a := by
  unfold gap
  omega

private theorem gap_pos {x : Nat → Nat} (mono : ∀ i j, i < j → x i < x j)
    {a b : Nat} (h : a ≠ b) : 0 < gap x a b := by
  have := mono a b
  have := mono b a
  unfold gap
  omega

private theorem gap_le {x : Nat → Nat} {M N : Nat} (mono : ∀ i j, i < j → x i < x j)
    (per : ∀ i, x (i+N) = x i + M) {s a b : Nat}
    (ha : s ≤ a ∧ a ≤ s+N) (hb : s ≤ b ∧ b ≤ s+N) :
    gap x a b ≤ M := by
  have weak (i j : Nat) (le : i ≤ j) : x i ≤ x j := by
    rcases Nat.eq_or_lt_of_le le with e | l
    · simp [e]
    · exact Nat.le_of_lt (mono _ _ l)
  have := per s
  have := weak _ _ ha.1
  have := weak _ _ ha.2
  have := weak _ _ hb.1
  have := weak _ _ hb.2
  unfold gap
  omega

private def edge (x : Nat → Nat) (w : Nat → α) (i j : Nat) := w (gap x i j)

omit [DecidableEq α] in
private theorem window {x : Nat → Nat} {M N : Nat} {w : Nat → α} {P : List α}
    (mono : ∀ i j, i < j → x i < x j) (per : ∀ i, x (i+N) = x i + M)
    (pr : Proper M w)
    (cov : ∀ i j, i < j → j ≤ i+N → w (x j - x i) ∈ P)
    (s : Nat) (V : List Nat) (rng : ∀ i ∈ V, s ≤ i ∧ i ≤ s+N) :
    free (edge x w) V ∧ uses (edge x w) V P := by
  constructor
  · intro a ha b hb c hc ab ac bc h₁ h₂
    have g := gap_pos mono ab
    have g' := gap_pos mono ac
    have g'' := gap_pos mono bc
    have f := gap_le mono per (rng a ha) (rng b hb)
    have f' := gap_le mono per (rng a ha) (rng c hc)
    have f'' := gap_le mono per (rng b hb) (rng c hc)
    unfold edge at h₁ h₂
    have sum : gap x a b + gap x b c = gap x a c ∨
        gap x a c + gap x b c = gap x a b ∨ gap x a b + gap x a c = gap x b c := by
      unfold gap
      omega
    rcases sum with h | h | h
    · apply pr _ _ g g'' (by omega) h₂
      rwa [h]
    · apply pr _ _ g' g'' (by omega) (h₁.symm.trans h₂)
      rw [h, h₁]
    · apply pr _ _ g g' (by omega) h₁
      rwa [h]
  · intro a ha b hb ab
    have := rng a ha
    have := rng b hb
    unfold edge
    rcases Nat.lt_or_gt_of_ne ab with l | l
    · rw [gap_eq mono l]
      exact cov _ _ l (by omega)
    · rw [gap_comm, gap_eq mono l]
      exact cov _ _ l (by omega)

private theorem slide {x : Nat → Nat} {M : Nat} {w : Nat → α} {P : List α}
    (mono : ∀ i j, i < j → x i < x j) (per : ∀ i, x (i+15) = x i + M)
    (pr : Proper M w) (hp : P.length = 3)
    (cov : ∀ i j, i < j → j ≤ i+15 → w (x j - x i) ∈ P)
    (i j : Nat) (h : i < j) (k : j ≤ i+15) :
    w (x j - x i) = w (x (i+16) - x j) := by
  let R := List.range' (i+1) 15
  let S := R.erase j
  have hr (a : Nat) : a ∈ R ↔ i < a ∧ a ≤ i+15 := by
    simp only [R, List.mem_range', Nat.one_mul]
    constructor
    · rintro ⟨l, hl, rfl⟩
      omega
    · intro b
      exact ⟨a-(i+1), by omega, by omega⟩
  have nd : R.Nodup := List.nodup_range'
  have mj : j ∈ R := (hr _).mpr ⟨h,k⟩
  have ns : S.Nodup := nd.erase j
  have js : j ∉ S := nd.not_mem_erase
  have sz : S.length = 14 := by
    rw [show S = R.erase j from rfl, List.length_erase_of_mem mj]
    simp [R]
  have mark (a : Nat) (ha : a ∈ S) := (hr a).mp (List.mem_of_mem_erase ha)
  let d := edge x w j i
  have dm : d ∈ P := by
    unfold d edge
    rw [gap_comm, gap_eq mono h]
    exact cov _ _ h k
  have eq (v : Nat) (ev : v = i ∨ v = i+16) :
      (cls (edge x w j) d (v :: S)).length = 5 := by
    let s := if v = i then i else i+1
    have range (z : Nat) (hz : z ∈ j :: v :: S) : s ≤ z ∧ z ≤ s+15 := by
      simp only [List.mem_cons] at hz
      have zrange : z = j ∨ z = v ∨ i < z ∧ z ≤ i+15 := hz.imp_right (fun q => q.imp_right (mark z))
      unfold s
      split <;> omega
    have vn : v ∉ S := fun t => by have := mark v t; omega
    have n : (j :: v :: S).Nodup :=
      List.nodup_cons.mpr ⟨fun t => (List.mem_cons.mp t).elim (by omega) js,
        List.nodup_cons.mpr ⟨vn,ns⟩⟩
    obtain ⟨no, col⟩ := window mono per pr cov _ _ range
    exact five hp (by simp [sz]) n no col d dm
  have u := eq i (.inl rfl)
  have v := eq (i+16) (.inr rfl)
  have e : edge x w j (i+16) = d := by
    apply Classical.byContradiction
    intro hn
    simp only [cls, List.filter_cons, decide_eq_true_eq, ite_eq_left (show edge x w j i = d from rfl),
      ite_eq_right hn, List.length_cons] at u v
    omega
  unfold d edge at e
  rw [gap_eq mono (show j < i+16 by omega), gap_comm x j i, gap_eq mono h] at e
  exact e.symm



/-- Periodic gaps and a proper difference colouring preclude even the
equality case of the three-colour Ramsey degree bound. -/
theorem noFifteen {x : Nat → Nat} {M : Nat} {w : Nat → α} {P : List α}
    (mono : ∀ i j, i < j → x i < x j) (per : ∀ i, x (i+15) = x i + M)
    (pr : Proper M w) (hp : P.length = 3)
    (cov : ∀ i j, i < j → j ≤ i+15 → w (x j - x i) ∈ P) :
    False := by
  have move := slide mono per pr hp cov
  have shift (i t : Nat) (a : 0 < t) (b : t ≤ 15) :
      w (x (i+t) - x i) = w (x (i+1+t) - x (i+1)) := by
    have r := move i (i+t) (by omega) (by omega)
    have s := move (i+t) (i+16) (by omega) (by omega)
    rw [show i+t+16 = i+1+t+15 by omega, show i+16 = i+1+15 by omega,
      per, per, Nat.add_sub_add_right] at s
    rw [show i+16 = i+1+15 by omega, per] at r
    exact r.trans s
  let F := fun t => w (x t - x 0)
  have base (t : Nat) (a : 0 < t) (b : t ≤ 15) (i : Nat) :
      w (x (i+t) - x i) = F t := by
    induction i with
    | zero => simp [F]
    | succ i ih => exact (shift i t a b).symm.trans ih
  have pal (t : Nat) (a : 0 < t) (b : t ≤ 15) : F t = F (16-t) := by
    have h := base (16-t) (by omega) (by omega) t
    rw [show t+(16-t) = 16 by omega] at h
    exact (move 0 t a b).trans h
  have diff : F 4 ≠ F 8 := by
    have m := mono 0 4 (by decide)
    have n := mono 4 8 (by decide)
    have q := mono 8 15 (by decide)
    have r : x 15 = x 0 + M := per 0
    have u := base 4 (by decide) (by decide) 4
    have v := pr (x 4 - x 0) (x 8 - x 4) (by omega) (by omega) (by omega) u.symm
    rw [show x 4 - x 0 + (x 8 - x 4) = x 8 - x 0 by omega] at v
    exact v
  let V := List.range' 1 15
  have rng (a : Nat) (ha : a ∈ 0 :: V) : 0 ≤ a ∧ a ≤ 0+15 := by
    simp only [V, List.mem_cons, List.mem_range', Nat.one_mul] at ha
    omega
  have nd : (0 :: V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_range'⟩
    simp [V, List.mem_range']
    omega
  obtain ⟨freeV, colV⟩ := window mono per pr cov 0 _ rng
  have deg := five hp (by simp [V]) nd freeV colV (F 4) (cov 0 4 (by decide) (by decide))
  have ev (k : Nat) (hk : 0 < k) : edge x w 0 k = F k := by
    unfold edge F
    rw [gap_eq mono hk]
  have equiv : edge x w 0 = F := by
    funext k
    cases k with
    | zero => simp [edge, gap, F]
    | succ k => exact ev _ (by omega)
  rw [equiv] at deg
  change (cls F (F 4) [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]).length = 5 at deg
  have p1 : F 15 = F 1 := (pal 1 (by decide) (by decide)).symm
  have p2 : F 14 = F 2 := (pal 2 (by decide) (by decide)).symm
  have p3 : F 13 = F 3 := (pal 3 (by decide) (by decide)).symm
  have p4 : F 12 = F 4 := (pal 4 (by decide) (by decide)).symm
  have p5 : F 11 = F 5 := (pal 5 (by decide) (by decide)).symm
  have p6 : F 10 = F 6 := (pal 6 (by decide) (by decide)).symm
  have p7 : F 9 = F 7 := (pal 7 (by decide) (by decide)).symm
  have step (k : Nat) (L : List Nat) :
      (cls F (F 4) (k :: L)).length =
      (cls F (F 4) L).length + if F k = F 4 then 1 else 0 := by
    by_cases e : F k = F 4 <;> simp [cls, e]
  simp only [step, p1, p2, p3, p4, p5, p6, p7, ite_eq_right diff.symm,
    show (cls F (F 4) []).length = 0 from rfl] at deg
  omega


/-- The ordinary four-colour degree recursion gives the second bound
needed below. A window of 66 vertices already suffices. -/
theorem noSixtySix {x : Nat → Nat} {M : Nat} {w : Nat → α} {P : List α}
    (mono : ∀ i j, i < j → x i < x j) (per : ∀ i, x (i+66) = x i + M)
    (pr : Proper M w) (hp : P.length = 4)
    (cov : ∀ i j, i < j → j ≤ i+66 → w (x j - x i) ∈ P) : False := by
  obtain ⟨fr, co⟩ := window mono per pr cov 0 (List.range 66)
    (by intro i hi; have := List.mem_range.mp hi; omega)
  have z := ramsey 4 _ _ _ hp List.nodup_range fr co
  rw [List.length_range, show bound 4 = 65 by rfl] at z
  omega

/-- Two colours cannot cover the six lifted points of two residues. -/
theorem noSix {x : Nat → Nat} {M : Nat} {w : Nat → α} {P : List α}
    (mono : ∀ i j, i < j → x i < x j) (per : ∀ i, x (i+6) = x i + M)
    (pr : Proper M w) (hp : P.length = 2)
    (cov : ∀ i j, i < j → j ≤ i+6 → w (x j - x i) ∈ P) : False := by
  obtain ⟨fr, co⟩ := window mono per pr cov 0 (List.range 6)
    (by intro i hi; have := List.mem_range.mp hi; omega)
  have z := ramsey 2 _ _ _ hp List.nodup_range fr co
  rw [List.length_range, show bound 2 = 5 by rfl] at z
  omega

end ClassicalSchur.Residues
