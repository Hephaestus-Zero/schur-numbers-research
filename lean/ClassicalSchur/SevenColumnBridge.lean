import ClassicalSchur.SevenColumnGeometry
import ClassicalSchur.SevenColumnCounting
import ClassicalSchur.SevenColumnParity
import ClassicalSchur.MixedPair546

/-! Connections between matched-site families and the conditional numerical
column bounds. Colouring and triangle-free estimates remain explicit. -/
namespace ClassicalSchur.SevenColumnBridge

open ClassicalSchur.SevenColumnGeometry
open scoped BigOperators
set_option maxRecDepth 2048

def colourCount (c : Nat → Fin 6) (d : Fin 6) : Nat :=
  ((actualMatched c).filter fun x => c x.val = d).card

def fullCount (c : Nat → Fin 6) (d : Fin 6) : Nat :=
  (fullColumns (actualMatched c) (fun x => c x.val) d).card

/-- Every matched positive site avoids the terminal colour. -/
theorem matched_ne_terminal {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    {x : Fin 546} (hx : x ∈ actualMatched c) : c x.val ≠ c 546 := by
  have hm := (Finset.mem_filter.mp hx).2
  have hxlt := x.isLt
  intro h
  have hsum : x.val + (546 - x.val) = 546 := by omega
  exact hc x.val (546 - x.val) (by omega) (by omega) (by omega)
    ⟨hm.2, by simpa [hsum] using hm.2.symm.trans h⟩

/-- The matched sites split into their five nonterminal colour families. -/
theorem colour_partition {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c) :
    (∑ d ∈ (Finset.univ.erase (c 546)), colourCount c d) = (actualMatched c).card := by
  classical
  unfold colourCount
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  apply Finset.filter_true_of_mem
  intro x hx
  simp [matched_ne_terminal hc hx]

/-- The full central-column budget for actual matched colour families. -/
theorem central_budget {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    (cs : Finset (Fin 6)) (hne : c 182 ∉ cs) :
    colourCount c (c 182) + ∑ d ∈ cs, fullCount c d ≤ 181 := by
  exact actual_column_budget hc cs hne

/-- Eight split sites among 1,...,545 leave 537 matched sites. -/
theorem matched_card_of_eight_split_sites (c : Nat → Fin 6)
    (h : (((Finset.univ.erase (0 : Fin 546)).filter
      fun x => c x.val ≠ c (546 - x.val))).card = 8) :
    (actualMatched c).card = 537 := by
  classical
  let positive := Finset.univ.erase (0 : Fin 546)
  have hmatch : positive.filter (fun x => c x.val = c (546 - x.val)) = actualMatched c := by
    ext x
    simp only [positive, actualMatched, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and]
    have hz : x ≠ 0 ↔ 0 < x.val := by
      constructor
      · intro hn; have : x.val ≠ 0 := by intro he; apply hn; exact Fin.ext he
        omega
      · intro hp he; subst x; simp at hp
    simpa [hz, and_comm]
  have hc := Finset.card_filter_add_card_filter_not
    (s := positive) (fun x => c x.val = c (546 - x.val))
  rw [hmatch] at hc
  change (actualMatched c).card + _ = 545 at hc
  change (positive.filter (fun x => c x.val ≠ c (546 - x.val))).card = 8 at h
  simp only [ne_eq] at h
  omega

/-- At most eight split sites among 1,...,545 leave at least 537
matched sites. -/
theorem matched_card_of_at_most_eight_split_sites (c : Nat → Fin 6)
    (h : (((Finset.univ.erase (0 : Fin 546)).filter
      fun x => c x.val ≠ c (546 - x.val))).card ≤ 8) :
    537 ≤ (actualMatched c).card := by
  classical
  let positive := Finset.univ.erase (0 : Fin 546)
  have hmatch : positive.filter (fun x => c x.val = c (546 - x.val)) = actualMatched c := by
    ext x
    simp only [positive, actualMatched, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and]
    have hz : x ≠ 0 ↔ 0 < x.val := by
      constructor
      · intro hn; have : x.val ≠ 0 := by intro he; apply hn; exact Fin.ext he
        omega
      · intro hp he; subst x; simp at hp
    simpa [hz, and_comm]
  have hc := Finset.card_filter_add_card_filter_not
    (s := positive) (fun x => c x.val = c (546 - x.val))
  rw [hmatch] at hc
  change (actualMatched c).card + _ = 545 at hc
  change (positive.filter (fun x => c x.val ≠ c (546 - x.val))).card ≤ 8 at h
  simp only [ne_eq] at h
  omega

/-- Containment of the lower mixed endpoints in four labels bounds the
number of split sites by eight, regardless of whether all four occur. -/
theorem split_sites_at_most_eight_of_listed {c : Nat → Fin 6} {a b d : Nat}
    (hform : MixedPair546.mixedLabels c ⊆ [182, a, b, d]) :
    (((Finset.univ.erase (0 : Fin 546)).filter
      fun x => c x.val ≠ c (546 - x.val))).card ≤ 8 := by
  classical
  let split : Finset (Fin 546) := (Finset.univ.erase 0).filter
    fun x => c x.val ≠ c (546 - x.val)
  let candidates : List Nat := [182, 364, a, 546-a, b, 546-b, d, 546-d]
  have hsmall : ∀ r, 1 ≤ r → r ≤ 272 → c r ≠ c (546-r) →
      r ∈ ([182,a,b,d] : List Nat) := by
    intro r hr hr' hm
    apply hform
    apply List.mem_filter.mpr
    exact ⟨List.mem_range'.mpr ⟨r-1, by omega, by omega⟩, decide_eq_true hm⟩
  have hsub : split.image Fin.val ⊆ candidates.toFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hx' := Finset.mem_filter.mp hx
    have hm : c x.val ≠ c (546 - x.val) := hx'.2
    have hxne : x ≠ 0 := (Finset.mem_erase.mp hx'.1).1
    have hxpos : 0 < x.val := by
      have hn : x.val ≠ 0 := by intro he; exact hxne (Fin.ext he)
      omega
    have hxlt := x.isLt
    have hx273 : x.val ≠ 273 := by intro he; apply hm; simp [he]
    simp only [List.mem_toFinset, candidates, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hlo : x.val ≤ 272
    · have hm' := hsmall x.val hxpos hlo hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with h | h | h | h <;> omega
    · have ht : 1 ≤ 546 - x.val := by omega
      have ht' : 546 - x.val ≤ 272 := by omega
      have hnot : c (546 - x.val) ≠ c (546 - (546 - x.val)) := by
        have he : 546 - (546 - x.val) = x.val := by omega
        simpa [he] using hm.symm
      have hm' := hsmall (546 - x.val) ht ht' hnot
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with h | h | h | h <;> omega
  have hcard := Finset.card_le_card hsub
  have hcand := List.toFinset_card_le candidates
  have himage : (split.image Fin.val).card = split.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ h => Fin.ext h)
  rw [himage] at hcard
  change split.card ≤ 8
  have hlen : candidates.length = 8 := by rfl
  omega

/-- Four distinct colours avoiding two distinct specified colours exhaust
the remaining palette. -/
theorem palette_exhausts (e L : Fin 6) (p : Fin 4 → Fin 6)
    (heL : e ≠ L) (hp : Function.Injective p)
    (hne : ∀ i, p i ≠ e ∧ p i ≠ L) :
    Finset.univ.image p = (Finset.univ.erase L).erase e := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    simp [hne i]
  · have hcard : (Finset.univ.image p).card = 4 := by
      rw [Finset.card_image_of_injOn (fun _ _ _ _ h => hp h)]
      decide
    rw [hcard]
    simp [Finset.card_erase_of_mem, heL]

/-- A designated colour and three others enumerate the four colours
outside the distinct central and terminal colours. -/
theorem exists_palette (e L C : Fin 6) (heL : e ≠ L)
    (hCe : C ≠ e) (hCL : C ≠ L) :
    ∃ p : Fin 4 → Fin 6, Function.Injective p ∧ p 0 = C ∧
      ∀ i, p i ≠ e ∧ p i ≠ L := by
  classical
  let s := ((Finset.univ : Finset (Fin 6)).erase L).erase e |>.erase C
  have hs : s.card = 3 := by simp [s, Finset.card_erase_of_mem, heL, hCe, hCL]
  let q : Fin 3 ↪o Fin 6 := s.orderEmbOfFin hs
  have hq : ∀ i, q i ≠ C ∧ q i ≠ e ∧ q i ≠ L := by
    intro i
    have hmem : q i ∈ s := s.orderEmbOfFin_mem hs i
    simpa [s] using hmem
  let p : Fin 4 → Fin 6 := Fin.cases C q
  refine ⟨p, ?_, by simp [p], ?_⟩
  · intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        have h' : C = q j := by simpa [p] using h
        exact False.elim ((hq j).1 h'.symm)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have h' : q i = C := by simpa [p] using h
        exact False.elim ((hq i).1 h')
      | succ j =>
        have h' : q i = q j := by simpa [p] using h
        exact congrArg Fin.succ (q.injective h')
  · intro i
    cases i using Fin.cases with
    | zero => simpa [p] using And.intro hCe hCL
    | succ i => simpa [p] using And.intro (hq i).2.1 (hq i).2.2

/-- Palette-indexed form of the 181-column budget. -/
theorem palette_budget {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    (p : Fin 4 → Fin 6) (hp : Function.Injective p)
    (hne : ∀ i, p i ≠ c 182) :
    colourCount c (c 182) + ∑ i, fullCount c (p i) ≤ 181 := by
  classical
  have h := central_budget hc (Finset.univ.image p) (by simp [hne])
  rw [Finset.sum_image (fun _ _ _ _ h => hp h)] at h
  exact h

/-- The four palette families, together with the central-colour family,
account for all matched sites. -/
theorem palette_partition {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    (p : Fin 4 → Fin 6) (hp : Function.Injective p)
    (heL : c 182 ≠ c 546) (hne : ∀ i, p i ≠ c 182 ∧ p i ≠ c 546) :
    (∑ i, colourCount c (p i)) + colourCount c (c 182) = (actualMatched c).card := by
  classical
  have hpall := palette_exhausts (c 182) (c 546) p heL hp hne
  have hs := colour_partition hc
  have he : c 182 ∈ Finset.univ.erase (c 546) := by simp [heL]
  have hsum := Finset.sum_erase_add (Finset.univ.erase (c 546)) (colourCount c) he
  rw [← hpall, Finset.sum_image (fun _ _ _ _ h => hp h)] at hsum
  exact hsum.trans hs

/-- Under the four stated reduced-family caps, the parity and column
arguments leave at most 536 actual matched sites. -/
theorem matched_bound_of_palette_caps {c : Nat → Fin 6}
    (hc : MixedPairCore.Proper 546 c) (p : Fin 4 → Fin 6)
    (hp : Function.Injective p) (heL : c 182 ≠ c 546)
    (hne : ∀ i, p i ≠ c 182 ∧ p i ≠ c 546)
    (h0 : colourCount c (p 0) - fullCount c (p 0) ≤ 61)
    (h1 : colourCount c (p 1) - fullCount c (p 1) ≤ 99)
    (h2 : colourCount c (p 2) - fullCount c (p 2) ≤ 99)
    (h3 : colourCount c (p 3) - fullCount c (p 3) ≤ 99) :
    (actualMatched c).card ≤ 536 := by
  have hb := palette_budget hc p hp (fun i => (hne i).1)
  have hpart := palette_partition hc p hp heL hne
  have hpar := SevenColumnParity.actual_matched_palette_parity hc p hp
  simp only [Fin.sum_univ_four] at hb hpart hpar
  change (colourCount c (p 0) - fullCount c (p 0)) % 2 +
    (colourCount c (p 1) - fullCount c (p 1)) % 2 +
    (colourCount c (p 2) - fullCount c (p 2)) % 2 +
    (colourCount c (p 3) - fullCount c (p 3)) % 2 ≤ 1 at hpar
  have hbound := SevenColumnCounting.matched_sites_bound_62
    (colourCount c (p 0)) (colourCount c (p 1)) (colourCount c (p 2))
    (colourCount c (p 3)) (colourCount c (c 182))
    (fullCount c (p 0)) (fullCount c (p 1)) (fullCount c (p 2)) (fullCount c (p 3))
    h0 h1 h2 h3 (by omega) hpar
  omega

/-- Eight split sites contradict the stated reduced-family caps. -/
theorem no_eight_split_sites_of_palette_caps {c : Nat → Fin 6}
    (hc : MixedPairCore.Proper 546 c) (p : Fin 4 → Fin 6)
    (hp : Function.Injective p) (heL : c 182 ≠ c 546)
    (hne : ∀ i, p i ≠ c 182 ∧ p i ≠ c 546)
    (h0 : colourCount c (p 0) - fullCount c (p 0) ≤ 61)
    (h1 : colourCount c (p 1) - fullCount c (p 1) ≤ 99)
    (h2 : colourCount c (p 2) - fullCount c (p 2) ≤ 99)
    (h3 : colourCount c (p 3) - fullCount c (p 3) ≤ 99)
    (hsplit : (((Finset.univ.erase (0 : Fin 546)).filter
      fun x => c x.val ≠ c (546 - x.val))).card = 8) : False := by
  have hle := matched_bound_of_palette_caps hc p hp heL hne h0 h1 h2 h3
  have heq := matched_card_of_eight_split_sites c hsplit
  omega

/-- A designated colour and the other three noncentral, nonterminal
colours cannot have these reduced-family caps when eight sites split. -/
theorem no_eight_split_sites_of_colour_caps {c : Nat → Fin 6}
    (hc : MixedPairCore.Proper 546 c) (C : Fin 6)
    (heL : c 182 ≠ c 546) (hCe : C ≠ c 182) (hCL : C ≠ c 546)
    (hC : colourCount c C - fullCount c C ≤ 61)
    (hother : ∀ d, d ≠ c 182 → d ≠ c 546 → d ≠ C →
      colourCount c d - fullCount c d ≤ 99)
    (hsplit : (((Finset.univ.erase (0 : Fin 546)).filter
      fun x => c x.val ≠ c (546 - x.val))).card = 8) : False := by
  obtain ⟨p, hp, hp0, hne⟩ := exists_palette (c 182) (c 546) C heL hCe hCL
  have hnotC : ∀ i, i ≠ 0 → p i ≠ C := by
    intro i hi heq
    apply hi
    apply hp
    simpa [hp0] using heq
  apply no_eight_split_sites_of_palette_caps hc p hp heL hne
  · simpa [hp0] using hC
  · exact hother _ (hne 1).1 (hne 1).2 (hnotC 1 (by decide))
  · exact hother _ (hne 2).1 (hne 2).2 (hnotC 2 (by decide))
  · exact hother _ (hne 3).1 (hne 3).2 (hnotC 3 (by decide))
  · exact hsplit

/-- The same contradiction only needs an upper bound of eight split sites. -/
theorem no_at_most_eight_split_sites_of_colour_caps {c : Nat → Fin 6}
    (hc : MixedPairCore.Proper 546 c) (C : Fin 6)
    (heL : c 182 ≠ c 546) (hCe : C ≠ c 182) (hCL : C ≠ c 546)
    (hC : colourCount c C - fullCount c C ≤ 61)
    (hother : ∀ d, d ≠ c 182 → d ≠ c 546 → d ≠ C →
      colourCount c d - fullCount c d ≤ 99)
    (hsplit : (((Finset.univ.erase (0 : Fin 546)).filter
      fun x => c x.val ≠ c (546 - x.val))).card ≤ 8) : False := by
  obtain ⟨p, hp, hp0, hne⟩ := exists_palette (c 182) (c 546) C heL hCe hCL
  have hnotC : ∀ i, i ≠ 0 → p i ≠ C := by
    intro i hi heq
    apply hi
    apply hp
    simpa [hp0] using heq
  have hle := matched_bound_of_palette_caps hc p hp heL hne
    (by simpa [hp0] using hC)
    (hother _ (hne 1).1 (hne 1).2 (hnotC 1 (by decide)))
    (hother _ (hne 2).1 (hne 2).2 (hnotC 2 (by decide)))
    (hother _ (hne 3).1 (hne 3).2 (hnotC 3 (by decide)))
  have hge := matched_card_of_at_most_eight_split_sites c hsplit
  omega

/-- Listed four-pair support containment is incompatible with these
reduced-family caps. The caps remain separate hypotheses. -/
theorem no_listed_support_of_colour_caps {c : Nat → Fin 6} {a b d : Nat}
    (hc : MixedPairCore.Proper 546 c) (C : Fin 6)
    (heL : c 182 ≠ c 546) (hCe : C ≠ c 182) (hCL : C ≠ c 546)
    (hC : colourCount c C - fullCount c C ≤ 61)
    (hother : ∀ d, d ≠ c 182 → d ≠ c 546 → d ≠ C →
      colourCount c d - fullCount c d ≤ 99)
    (hform : MixedPair546.mixedLabels c ⊆ [182,a,b,d]) : False :=
  no_at_most_eight_split_sites_of_colour_caps hc C heL hCe hCL hC hother
    (split_sites_at_most_eight_of_listed hform)

end ClassicalSchur.SevenColumnBridge
