/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Midpoint
import ClassicalSchur.LockedData545

/-! Disjoint blocker certificates. A node either charges an unused support
against the current arrival, or branches on a new departure. -/
namespace ClassicalSchur.Locked545

inductive Cert where
  | done
  | charge (u v : ℕ) (rest : Cert)
  | split (a : ℕ) (left right : ℕ → Cert)

def mark (m u v : ℕ) := m ||| (1 <<< u) ||| (1 <<< v)

def validEdge (p t j m u v : ℕ) : Bool :=
  decide (1 ≤ u ∧ u ≤ 545 ∧ 1 ≤ v ∧ v ≤ 545) &&
  !m.testBit u && !m.testBit v &&
  ((p >>> (3 * (u - 1))) % 8 == j) &&
  ((p >>> (3 * (v - 1))) % 8 == j) &&
  (u + v == t || u + t == v || v + t == u || t + t == u)

def check (p c : ℕ) : Cert → ℕ → ℕ → ℕ → ℕ → Bool
  | .done, _, _, _, n => n == 0
  | .charge u v rest, t, j, m, n =>
    validEdge p t j m u v && check p c rest t j (mark m u v) (n-1)
  | .split a l r, _, _, m, n =>
    decide (1 ≤ a ∧ a ≤ 273) &&
    (List.range 6).all fun j => j == c ||
      (check p c (l j) a j m n && check p c (r j) (546-a) j m n)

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

theorem check_sound {w f : ℕ → Fin 6} {p : ℕ}
    (decode : ∀ i, 1 ≤ i → i ≤ 545 → ∀ j : Fin 6,
      (p >>> (3 * (i - 1))) % 8 = j.val → w i = j)
    (hf : SchurColoring 546 f) (tree : Cert) (t m n : ℕ)
    (ht : 1 ≤ t ∧ t ≤ 546)
    (h : check p (f 546).val tree t (f t).val m n = true) :
    n ≤ (changes w f m).card := by
  induction tree generalizing t m n with
  | done => simp [check] at h; omega
  | charge u v rest ih =>
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨he,hr⟩ := h
    simp only [validEdge, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_iff_eq, Bool.or_eq_true] at he
    obtain ⟨⟨⟨⟨⟨⟨hu,hu',hv,hv'⟩,mu⟩,mv⟩,pu⟩,pv⟩,eq⟩ := he
    have hd : w u ≠ f u ∨ w v ≠ f v := by
      by_contra! same
      have a := same.1.symm.trans (decode u hu hu' (f t) pu)
      have b := same.2.symm.trans (decode v hv hv' (f t) pv)
      rcases eq with ((e|e)|e)|e
      · exact hf u v hu hv (by omega) (a.trans b.symm) (by rw [e,a])
      · exact hf u t hu ht.1 (by omega) a (by rw [e,a,b])
      · exact hf v t hv ht.1 (by omega) b (by rw [e,a,b])
      · exact hf t t ht.1 ht.1 (by omega) rfl (by rw [e,a])
    have hs := shrink ⟨hu,hu'⟩ ⟨hv,hv'⟩ mu mv hd
    have hi := ih t _ _ ht hr
    omega
  | split a l r il ir =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ha,hb⟩,all⟩ := h
    by_cases eq : f a = f 546
    · have ne : f (546-a) ≠ f 546 := by
        intro e
        exact hf a (546-a) ha (by omega) (by omega) (eq.trans e.symm)
          (by rw [show a+(546-a)=546 by omega, eq])
      exact ir (f (546-a)).val (546-a) m n (by omega)
        ((all _ (f (546-a)).isLt).resolve_left (fun h => ne (Fin.ext h))).2
    · exact il (f a).val a m n (by omega)
        ((all _ (f a).isLt).resolve_left (fun h => eq (Fin.ext h))).1

/-- Decode two ten-bit site indices per charge. All digits are checked by check. -/
def chain : ℕ → ℕ → Cert → Cert
  | 0, _, tree => tree
  | n+1, x, tree => .charge (x % 1024) ((x >>> 10) % 1024) (chain n (x >>> 20) tree)

def six (a b c d e f : Cert) : ℕ → Cert
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

/-- The fifth pattern and terminal colour 3 have the weaker certificate. -/
def editBound (K : List ℕ) (c : ℕ) : ℕ :=
  if K = cores[4]! ∧ c = 3 then 51 else 52

def pass (K : List ℕ) (g : ℕ → Cert) : Bool :=
  (List.range 6).all fun c => check (pack K) c (g c) 546 c 0 (editBound K c)

end ClassicalSchur.Locked545
