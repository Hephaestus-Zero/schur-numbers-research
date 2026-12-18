/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColourPresence

/-!
# Transfer through complementary pairs

A monochromatic triple in a pullback to five colours must use at least
two mixed occurrences. Repeated occurrences count separately.
-/
namespace ClassicalSchur.MixedPairCore

def Proper {k : Nat} (n : Nat) (c : Nat → Fin k) : Prop :=
  ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n → ¬ (c x = c y ∧ c y = c (x+y))

def NoFive : Prop := ∀ f : Nat → Fin 5, ¬ Proper 161 f

def rep (n r : Nat) : Nat := min r (n-r)
def Mixed {k : Nat} (n : Nat) (c : Nat → Fin k) (r : Nat) : Prop := c r ≠ c (n-r)
def pull (n u i : Nat) : Nat := rep n (u*i % n)

def Available {k : Nat} (n : Nat) (c : Nat → Fin k) (r : Nat) (p : Fin k) : Prop :=
  p ≠ c n ∧ (c r = p ∨ c (n-r) = p)

theorem available {n : Nat} {c : Nat → Fin 6} (hc : Proper n c)
    {r : Nat} (hr : 0 < r) (hrn : r < n) : ∃ p, Available n c r p := by
  by_cases h : c r = c n
  · refine ⟨c (n-r), ?_, Or.inr rfl⟩
    intro h'
    have hs : r+(n-r)=n := by omega
    exact hc r (n-r) (by omega) (by omega) (by omega)
      ⟨h.trans h'.symm, by simpa [hs] using h'⟩
  · exact ⟨c r,h,Or.inl rfl⟩

theorem rep_bounds {n r : Nat} (hr : 0 < r) (hrn : r < n) :
    0 < rep n r ∧ rep n r < n := by
  unfold rep
  omega

theorem available_unfold {n r : Nat} (hr : r < n) {c : Nat → Fin 6} {p : Fin 6}
    (h : Available n c (rep n r) p) : Available n c r p := by
  have hn : n-(n-r)=r := by omega
  by_cases hle : r ≤ n-r
  · simpa [rep, Nat.min_eq_left hle] using h
  · simp only [rep, Nat.min_eq_right (by omega : n-r ≤ r), Available, hn] at h ⊢
    exact ⟨h.1,h.2.symm⟩

theorem mixed_rep {n r : Nat} (hr : r < n) {c : Nat → Fin 6} :
    Mixed n c (rep n r) ↔ Mixed n c r := by
  have hn : n-(n-r)=r := by omega
  by_cases hle : r ≤ n-r
  · simp [rep, Nat.min_eq_left hle]
  · simp only [rep, Nat.min_eq_right (by omega : n-r ≤ r), Mixed, hn]
    exact ⟨Ne.symm,Ne.symm⟩

/-- A modular triple with an intact addend gives an ordinary triple. -/
theorem no_oriented {n a b z : Nat} {c : Nat → Fin 6} (hc : Proper n c)
    (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n) (hz : 0 < z ∧ z < n)
    (hs : (a+b)%n=z) (hab : c a = c b) (hbz : c b = c z)
    (hintact : c a = c (n-a) ∨ c b = c (n-b)) : False := by
  have hsplit : a+b=z ∨ a+b=n+z := by
    by_cases h : a+b < n
    · exact Or.inl (by simpa [Nat.mod_eq_of_lt h] using hs)
    · right
      rw [Nat.mod_eq_sub_mod (by omega : n ≤ a+b),
        Nat.mod_eq_of_lt (by omega : a+b-n < n)] at hs
      omega
  rcases hsplit with h | h
  · exact hc a b (by omega) (by omega) (by omega) ⟨hab, by simpa [h] using hbz⟩
  · rcases hintact with ha' | hb'
    · have he : z+(n-a)=b := by omega
      exact hc z (n-a) (by omega) (by omega) (by omega)
        ⟨hbz.symm.trans (hab.symm.trans ha'), by simpa [he] using ha'.symm.trans hab⟩
    · have he : z+(n-b)=a := by omega
      exact hc z (n-b) (by omega) (by omega) (by omega)
        ⟨hbz.symm.trans hb', by simpa [he] using hb'.symm.trans hab.symm⟩

theorem neg_sum {n a b z : Nat}
    (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n) (hz : 0 < z ∧ z < n)
    (hs : (a+b)%n=z) : ((n-a)+(n-b))%n=n-z := by
  by_cases h : a+b<n
  · rw [Nat.mod_eq_of_lt h] at hs
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ (n-a)+(n-b)),
      Nat.mod_eq_of_lt (by omega : (n-a)+(n-b)-n < n)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ a+b), Nat.mod_eq_of_lt (by omega : a+b-n<n)] at hs
    rw [Nat.mod_eq_of_lt (by omega : (n-a)+(n-b)<n)]
    omega

/-- If the prescribed colours can be read in at most one mixed occurrence,
orient the three sites and use the ordinary Schur rule. -/
theorem no_lifted {n a b z : Nat} {c : Nat → Fin 6} (hc : Proper n c)
    (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n) (hz : 0 < z ∧ z < n)
    (hs : (a+b)%n=z) {p : Fin 6} (pa : Available n c a p)
    (pb : Available n c b p) (pz : Available n c z p)
    (hclean :
      (c a = c (n-a) ∧ c b = c (n-b)) ∨
      (c a = c (n-a) ∧ c z = c (n-z)) ∨
      (c b = c (n-b) ∧ c z = c (n-z))) : False := by
  classical
  have readBoth {r : Nat} (h : c r = c (n-r)) (hp : Available n c r p) :
      c r = p ∧ c (n-r)=p := by
    rcases hp.2 with e | e
    · exact ⟨e,h.symm.trans e⟩
    · exact ⟨h.trans e,e⟩
  have hna : n-(n-a)=a := by omega
  have hnb : n-(n-b)=b := by omega
  have hab : c a = c (n-a) ∨ c b = c (n-b) := by
    rcases hclean with h | h | h
    · exact Or.inl h.1
    · exact Or.inl h.1
    · exact Or.inr h.1
  have forward : c a=p → c b=p → c z=p → False := by
    intro xa xb xz
    exact no_oriented hc ha hb hz hs (xa.trans xb.symm) (xb.trans xz.symm) hab
  have backward : c (n-a)=p → c (n-b)=p → c (n-z)=p → False := by
    intro xa xb xz
    apply no_oriented hc (a := n-a) (b := n-b) (z := n-z)
      (by omega) (by omega) (by omega) (neg_sum ha hb hz hs) (xa.trans xb.symm) (xb.trans xz.symm)
    simpa [hna,hnb] using hab.imp Eq.symm Eq.symm
  rcases hclean with h | h | h
  · rcases pz.2 with e | e
    · exact forward (readBoth h.1 pa).1 (readBoth h.2 pb).1 e
    · exact backward (readBoth h.1 pa).2 (readBoth h.2 pb).2 e
  · rcases pb.2 with e | e
    · exact forward (readBoth h.1 pa).1 e (readBoth h.2 pz).1
    · exact backward (readBoth h.1 pa).2 e (readBoth h.2 pz).2
  · rcases pa.2 with e | e
    · exact forward e (readBoth h.1 pb).1 (readBoth h.2 pz).1
    · exact backward e (readBoth h.1 pb).2 (readBoth h.2 pz).2

/-- For each permitted multiplier, any non-endpoint colour selection has a
monochromatic pullback triple. -/
theorem pull_mono {n u : Nat} {c : Nat → Fin 6} (hfive : NoFive)
    {d : Nat → Fin 6}
    (hd : ∀ i, 0 < i → i ≤ 161 → Available n c (pull n u i) (d i)) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x+y ≤ 161 ∧ d x=d y ∧ d y=d (x+y) := by
  classical
  by_cases hh : ∃ x y, 0 < x ∧ 0 < y ∧ x+y ≤ 161 ∧ d x=d y ∧ d y=d (x+y)
  · exact hh
  · exfalso
    apply hfive (fun i => ColourPresence.encode (c n) (d i))
    intro x y hx hy hxy h
    apply hh
    have ax := (hd x hx (by omega)).1
    have ay := (hd y hy (by omega)).1
    have az := (hd (x+y) (by omega) hxy).1
    exact ⟨x,y,hx,hy,hxy,ColourPresence.encode_injective ax ay h.1,
      ColourPresence.encode_injective ay az h.2⟩

end ClassicalSchur.MixedPairCore

namespace ClassicalSchur.MixedPairCore

def selected {n : Nat} (c : Nat → Fin 6) (r : Nat) : Nat :=
  if c r = c n then n-r else r

theorem selected_available {n r : Nat} {c : Nat → Fin 6} (hc : Proper n c)
    (hr : 0 < r) (hrn : r < n) : Available n c r (c (selected (n := n) c r)) := by
  unfold selected
  by_cases h : c r = c n
  · simp only [h]
    refine ⟨?_,Or.inr rfl⟩
    intro h'
    have hs : r+(n-r)=n := by omega
    exact hc r (n-r) (by omega) (by omega) (by omega)
      ⟨h.trans h'.symm, by simpa [hs] using h'⟩
  · simp only [h, ↓reduceIte]
    exact ⟨h,Or.inl rfl⟩

theorem pull_triple_residue {n u x y : Nat} :
    (u*x % n + u*y % n) % n = u*(x+y) % n := by
  rw [← Nat.add_mod, Nat.mul_add]

/-- A clean multiplier yields a contradiction to the five-colour bound. -/
theorem no_clean_pull {n u : Nat} {c : Nat → Fin 6} (hc : Proper n c) (hfive : NoFive) (hn : 0 < n)
    (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u*i % n)
    (hclean : ∀ x y, 0 < x → 0 < y → x+y ≤ 161 →
      let ok := fun i => c (pull n u i) = c (n-pull n u i)
      (ok x ∧ ok y) ∨ (ok x ∧ ok (x+y)) ∨ (ok y ∧ ok (x+y))) : False := by
  let d := fun i => c (selected (n := n) c (pull n u i))
  have hd : ∀ i, 0 < i → i ≤ 161 → Available n c (pull n u i) (d i) := by
    intro i hi hii
    obtain ⟨h1,h2⟩ := rep_bounds (hpos i hi hii) (Nat.mod_lt _ hn)
    exact selected_available hc h1 h2
  obtain ⟨x,y,hx,hy,hxy,e1,e2⟩ := pull_mono hfive hd
  have hx' : 0 < u*x%n ∧ u*x%n < n := ⟨hpos x hx (by omega), Nat.mod_lt _ hn⟩
  have hy' : 0 < u*y%n ∧ u*y%n < n := ⟨hpos y hy (by omega), Nat.mod_lt _ hn⟩
  have hz' : 0 < u*(x+y)%n ∧ u*(x+y)%n < n := ⟨hpos (x+y) (by omega) hxy, Nat.mod_lt _ hn⟩
  have px := available_unfold hx'.2 (hd x hx (by omega))
  have py := available_unfold hy'.2 (hd y hy (by omega))
  have pz := available_unfold hz'.2 (hd (x+y) (by omega) hxy)
  rw [← e1] at py
  rw [← e2, ← e1] at pz
  apply no_lifted hc hx' hy' hz' pull_triple_residue px py pz
  have hc' := hclean x y hx hy hxy
  classical
  have eqr (r : Nat) (hr : r < n) :
      c (rep n r) = c (n-rep n r) ↔ c r = c (n-r) := by
    by_cases h : r ≤ n-r
    · simp [rep, Nat.min_eq_left h]
    · simp only [rep, Nat.min_eq_right (by omega : n-r ≤ r), show n-(n-r)=r by omega]
      exact ⟨Eq.symm,Eq.symm⟩
  simpa only [pull, eqr _ hx'.2, eqr _ hy'.2, eqr _ hz'.2] using hc'

end ClassicalSchur.MixedPairCore
