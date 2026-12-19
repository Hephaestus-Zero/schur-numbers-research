/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Ramsey

namespace ClassicalSchur

/-- A finite vertex set whose edges use at most `k` colours and have no
monochromatic triangle has fewer than `N` vertices, assuming the stated
triangle Ramsey bound. Vertices may have any nonempty type equipped with an
embedding into the natural numbers. -/
theorem finite_card_lt_of_triangle_free {α : Type*} [DecidableEq α] [Nonempty α]
    {k N m : ℕ} (hR : TriangleRamsey k N) (encode : α ↪ ℕ)
    (V : Finset α) (K : Finset (Fin m)) (edge : α → α → Fin m)
    (hK : K.card ≤ k)
    (hcolour : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → edge x y ∈ K)
    (hfree : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      x ≠ y → y ≠ z → x ≠ z →
      ¬ (edge x y = edge y z ∧ edge x y = edge x z)) :
    V.card < N := by
  classical
  let decode : ℕ → α := Function.invFun encode
  have hdecode (x : α) : decode (encode x) = x :=
    Function.leftInverse_invFun encode.injective x
  by_contra h
  have hcard : N ≤ (V.image encode).card := by
    rw [Finset.card_image_of_injective _ encode.injective]
    omega
  have hpalette : (K.image Fin.val).card ≤ k := by
    rw [Finset.card_image_of_injective _ Fin.val_injective]
    exact hK
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, habc, hac⟩ :=
    hR (V.image encode) (K.image Fin.val)
      (fun a b => (edge (decode a) (decode b)).val) hpalette hcard (by
        intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        rw [hdecode, hdecode]
        exact Finset.mem_image.mpr ⟨_, hcolour x hx y hy (by
          intro heq; subst y; exact (lt_irrefl _) hab), rfl⟩)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
  simp only [hdecode] at habc hac
  exact hfree x hx y hy z hz
    (by intro e; subst y; exact (lt_irrefl _) hab)
    (by intro e; subst z; exact (lt_irrefl _) hbc)
    (by intro e; subst z; exact (lt_irrefl _) (lt_trans hab hbc))
    ⟨Fin.ext habc, Fin.ext hac⟩

/-- Excluding two distinct colours from every edge of a `(k + 2)`-colouring
leaves `k` colours, so a triangle-free vertex set has fewer than `N`
vertices under `R_k(3) ≤ N`. -/
theorem finite_card_lt_of_two_avoided {α : Type*} [DecidableEq α] [Nonempty α] {k N : ℕ}
    (hR : TriangleRamsey k N) (encode : α ↪ ℕ) (V : Finset α)
    (edge : α → α → Fin (k + 2)) (a b : Fin (k + 2)) (hab : a ≠ b)
    (ha : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → edge x y ≠ a)
    (hb : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → edge x y ≠ b)
    (hfree : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      x ≠ y → y ≠ z → x ≠ z →
      ¬ (edge x y = edge y z ∧ edge x y = edge x z)) :
    V.card < N := by
  classical
  let K : Finset (Fin (k + 2)) := (Finset.univ.erase a).erase b
  have hK : K.card ≤ k := by
    have hbmem : b ∈ (Finset.univ : Finset (Fin (k + 2))).erase a := by simp [Ne.symm hab]
    dsimp [K]
    rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp
  exact finite_card_lt_of_triangle_free hR encode V K edge hK (by
    intro x hx y hy hxy
    simp only [K, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨hb x hx y hy hxy, ha x hx y hy hxy⟩) hfree

/-- In a six-colour setting, excluding two distinct colours from every
edge leaves four colours. The conclusion uses the explicitly supplied
four-colour Ramsey bound. -/
theorem finite_card_le_61_of_two_avoided {α : Type*} [DecidableEq α] [Nonempty α]
    (hR : TriangleRamsey 4 62) (encode : α ↪ ℕ) (V : Finset α)
    (edge : α → α → Fin 6) (a b : Fin 6) (hab : a ≠ b)
    (ha : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → edge x y ≠ a)
    (hb : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → edge x y ≠ b)
    (hfree : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      x ≠ y → y ≠ z → x ≠ z →
      ¬ (edge x y = edge y z ∧ edge x y = edge x z)) :
    V.card ≤ 61 := by
  have := finite_card_lt_of_two_avoided (k := 4) hR encode V edge a b hab ha hb hfree
  omega

end ClassicalSchur
