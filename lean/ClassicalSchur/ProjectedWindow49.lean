import Mathlib

/-! Finite projected-window witnesses and arithmetic for the 49-site bound.
The link from a Schur colouring to the hypotheses is separate. -/

namespace ClassicalSchur.ProjectedWindow49

/-- A projected triangle has two consecutive steps in `{7,8}`. -/
def Clean (s : Finset (Fin 26)) : Prop :=
  ∀ x ∈ s, ∀ a ∈ ({7, 8} : Finset (Fin 26)),
    ∀ b ∈ ({7, 8} : Finset (Fin 26)), x + a ∈ s → x + a + b ∉ s

instance (s : Finset (Fin 26)) : Decidable (Clean s) := by
  unfold Clean
  infer_instance

def window : Finset (Fin 26) := (Finset.range 14).image fun x => ⟨x % 26, by omega⟩

def parityWitness : Finset (Fin 26) :=
  (Finset.range 8).image fun x => ⟨(2*x) % 26, by omega⟩

def holeWitness (h : ℕ) : Finset (Fin 26) :=
  if h ≤ 11 then
    (Finset.range 14).image fun x => ⟨(h+1+x) % 26, by omega⟩
  else
    ((Finset.range 7).image fun x => ⟨(1+x) % 26, by omega⟩) ∪
    ((Finset.range 7).image fun x => ⟨(h+1+x) % 26, by omega⟩)

theorem window_check : window.card = 14 ∧ Clean window := by decide
theorem parity_check : parityWitness.card = 8 ∧ Clean parityWitness := by decide

/-- Translating all sites preserves projected-triangle cleanness. -/
theorem clean_translate {s : Finset (Fin 26)} (h : Clean s) (t : Fin 26) :
    Clean (s.image fun x => x + t) := by
  intro x hx a ha b hb hxa hxab
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hya : y + a ∈ s := by
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hxa
    have hz' : z = y + a := by
      apply add_right_cancel (b := t)
      calc
        z + t = (y+t)+a := he
        _ = (y+a)+t := by ac_rfl
    simpa [hz'] using hz
  have hyab : y + a + b ∈ s := by
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hxab
    have hz' : z = y + a + b := by
      apply add_right_cancel (b := t)
      calc
        z + t = (y+t)+a+b := he
        _ = (y+a+b)+t := by ac_rfl
    simpa [hz'] using hz
  exact h y hy a ha b hb hya hyab

/-- Reflection preserves cleanness: reverse the order of the two steps. -/
theorem clean_reflect {s : Finset (Fin 26)} (h : Clean s) :
    Clean (s.image fun x => -x) := by
  intro x hx a ha b hb hxa hxab
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hxab
  obtain ⟨y, hy, he'⟩ := Finset.mem_image.mp hxa
  obtain ⟨w, hw, he''⟩ := Finset.mem_image.mp hx
  have hy' : y = z + b := by
    have heq : -y = -(z+b) := by
      simp only [neg_add_rev]
      rw [he, he']
      abel
    exact neg_injective heq
  have hw' : w = z + b + a := by
    have heq : -w = -(z+b+a) := by
      simp only [neg_add_rev]
      rw [he, he'']
      abel
    exact neg_injective heq
  apply h z hz b hb a ha
  · simpa [hy'] using hy
  · simpa [hw'] using hw

/-- The 13 possible separations of two holes have explicit clean witnesses. -/
theorem hole_checks : ∀ h ∈ Finset.Icc 1 13,
    (holeWitness h).card = 14 ∧ (0 : Fin 26) ∉ holeWitness h ∧
    (⟨h % 26, by omega⟩ : Fin 26) ∉ holeWitness h ∧ Clean (holeWitness h) := by
  decide

private theorem normalizable : ∀ d : Fin 26, d ≠ 0 →
    ∃ h ∈ Finset.Icc 1 13, d = Fin.ofNat 26 h ∨ d = -Fin.ofNat 26 h := by
  decide

/-- Every two distinct holes can be avoided by a clean 14-site set. -/
theorem clean_fourteen_avoiding_two (x y : Fin 26) (hne : x ≠ y) :
    ∃ s : Finset (Fin 26), s.card = 14 ∧ x ∉ s ∧ y ∉ s ∧ Clean s := by
  have hd : y - x ≠ 0 := by intro he; apply hne; exact (sub_eq_zero.mp he).symm
  obtain ⟨h, hh, hcase⟩ := normalizable (y-x) hd
  obtain ⟨hc, hzero, hhnot, hclean⟩ := hole_checks h hh
  have hex : ∃ s : Finset (Fin 26), s.card = 14 ∧ 0 ∉ s ∧
      y-x ∉ s ∧ Clean s := by
    rcases hcase with he | he
    · refine ⟨holeWitness h, hc, hzero, ?_, hclean⟩
      simpa [he, Fin.ofNat] using hhnot
    · refine ⟨(holeWitness h).image Neg.neg, ?_, ?_, ?_, clean_reflect hclean⟩
      · simpa [Finset.card_image_of_injective _ neg_injective] using hc
      · intro hm
        obtain ⟨z, hz, hez⟩ := Finset.mem_image.mp hm
        have : z = 0 := by apply neg_injective; simpa using hez
        exact hzero (this ▸ hz)
      · intro hm
        obtain ⟨z, hz, hez⟩ := Finset.mem_image.mp hm
        have hz' : z = Fin.ofNat 26 h := neg_injective (hez.trans he)
        exact hhnot (by simpa [hz', Fin.ofNat] using hz)
  obtain ⟨s, hs, h0, hy, hclean⟩ := hex
  refine ⟨s.image (fun z => z+x), ?_, ?_, ?_, clean_translate hclean x⟩
  · have hinj : Function.Injective (fun z : Fin 26 => z+x) := by
      intro a b he
      exact add_right_cancel he
    rw [Finset.card_image_of_injective _ hinj]
    exact hs
  · intro hm
    obtain ⟨z, hz, hez⟩ := Finset.mem_image.mp hm
    have hz' : z = 0 := by apply add_right_cancel (b := x); simpa using hez
    exact h0 (hz' ▸ hz)
  · intro hm
    obtain ⟨z, hz, hez⟩ := Finset.mem_image.mp hm
    have hz' : z = y-x := by apply add_right_cancel (b := x); simpa using hez
    exact hy (hz' ▸ hz)

/-- A 24-site set always contains a clean set of size 14. -/
theorem twenty_four_contains_clean (A : Finset (Fin 26)) (hA : A.card = 24) :
    ∃ s ⊆ A, s.card = 14 ∧ Clean s := by
  have hc : Aᶜ.card = 2 := by rw [Finset.card_compl, hA]; decide
  obtain ⟨x, y, hne, hholes⟩ := Finset.card_eq_two.mp hc
  obtain ⟨s, hs, hx, hy, hclean⟩ := clean_fourteen_avoiding_two x y hne
  refine ⟨s, ?_, hs, hclean⟩
  intro z hz
  by_contra hn
  have hz' : z ∈ Aᶜ := Finset.mem_compl.mpr hn
  rw [hholes] at hz'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
  rcases hz' with he | he
  · exact hx (he ▸ hz)
  · exact hy (he ▸ hz)

/-- On the 26-cycle, 14-periodicity implies 2-periodicity. -/
theorem period14_implies_period2 {α : Type*} (f : Fin 26 → α)
    (h : ∀ i, f (i + 14) = f i) : ∀ i, f (i + 2) = f i := by
  intro i
  have hcycle : (i + 14) + 14 = i + 2 := by
    rw [add_assoc]
    congr 1
  rw [← hcycle, h, h]

/-- Fourteen successive values on the cyclic index set, counted with
multiplicity in the natural interval of offsets. -/
def windowSum (f : Fin 26 → ℕ) (i : Fin 26) : ℕ :=
  ∑ k ∈ Finset.range 14, f (i + Fin.ofNat 26 k)

theorem sum_windows (f : Fin 26 → ℕ) :
    (∑ i : Fin 26, windowSum f i) = 14 * ∑ i : Fin 26, f i := by
  simp only [windowSum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _k ∈ Finset.range 14, ∑ i : Fin 26, f i := by
      apply Finset.sum_congr rfl
      intro k _
      exact Equiv.sum_comp (Equiv.addRight (Fin.ofNat 26 k)) f
    _ = _ := by simp

/-- Equal consecutive window sums give 14-periodicity. -/
theorem tight_windows_period14 (f : Fin 26 → ℕ)
    (h : ∀ i, windowSum f i = windowSum f (i+1)) :
    ∀ i, f (i+14) = f i := by
  intro i
  have hs := Finset.sum_range_succ (fun k => f (i + Fin.ofNat 26 k)) 14
  have ht := Finset.sum_range_succ' (fun k => f (i + Fin.ofNat 26 k)) 14
  have hcommon :
      (∑ k ∈ Finset.range 14, f (i + Fin.ofNat 26 (k + 1))) =
        windowSum f (i + 1) := by
    unfold windowSum
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_ofNat]
    omega
  rw [hcommon] at ht
  have hi := h i
  simp only [windowSum] at hs ht hi
  simp only [Fin.ofNat_zero, add_zero] at hs ht
  clear h hcommon
  change _ = _ + f (i + 14) at hs
  omega

/-- Iterating a 2-period on the 26-cycle. -/
theorem period2_iterate {α : Type*} (f : Fin 26 → α)
    (h : ∀ i, f (i+2) = f i) (i : Fin 26) (k : ℕ) :
    f (i + Fin.ofNat 26 (2*k)) = f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : Fin.ofNat 26 (2*(k+1)) = Fin.ofNat 26 (2*k) + 2 := by
      apply Fin.ext
      simp [Fin.val_add]
      omega
    rw [hk, ← add_assoc, h, ih]

/-- A nonempty two-periodic set contains an eight-site clean parity witness. -/
theorem period2_contains_clean_eight (A : Finset (Fin 26)) (hA : A.Nonempty)
    (hperiod : ∀ i, (i+2 ∈ A ↔ i ∈ A)) :
    ∃ s ⊆ A, s.card = 8 ∧ Clean s := by
  obtain ⟨i, hi⟩ := hA
  let f : Fin 26 → Bool := fun x => decide (x ∈ A)
  have hf : ∀ x, f (x+2) = f x := by
    intro x
    by_cases hx : x ∈ A
    · have hx' := (hperiod x).2 hx
      simp [f, hx, hx']
    · have hx' : x+2 ∉ A := fun hh => hx ((hperiod x).1 hh)
      simp [f, hx, hx']
  refine ⟨parityWitness.image (fun z => z+i), ?_, ?_, clean_translate parity_check.2 i⟩
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hv
    have hk' := period2_iterate f hf i k
    have hfi : f i = true := by simp [f, hi]
    have hmember : i + Fin.ofNat 26 (2*k) ∈ A := by
      have : f (i + Fin.ofNat 26 (2*k)) = true := hk'.trans hfi
      simpa [f] using this
    rw [← he]
    simpa [Fin.ofNat, add_comm] using hmember
  · have hinj : Function.Injective (fun z : Fin 26 => z+i) := by
      intro a b he
      exact add_right_cancel he
    rw [Finset.card_image_of_injective _ hinj]
    exact parity_check.1

/-- Tight window sums force the membership function to have period two. -/
theorem constant_windows_membership_period2 (A : Finset (Fin 26))
    (h : ∀ i, windowSum (fun x => if x ∈ A then 1 else 0) i = 7) :
    ∀ i, (i+2 ∈ A ↔ i ∈ A) := by
  let f : Fin 26 → ℕ := fun x => if x ∈ A then 1 else 0
  have hw : ∀ i, windowSum f i = windowSum f (i+1) := by
    intro i
    rw [h i, h (i+1)]
  have hp := period14_implies_period2 f (tight_windows_period14 f hw)
  intro i
  have he := hp i
  dsimp [f] at he
  split_ifs at he <;> simp_all

/-- Summing 26 window bounds gives the 14-to-26 averaging inequality. -/
theorem window_average_bound (A : Finset (Fin 26)) (j : ℕ)
    (hbound : ∀ i, windowSum (fun x => if x ∈ A then 1 else 0) i ≤ j) :
    7*A.card ≤ 13*j := by
  have hsum : (∑ i : Fin 26, windowSum (fun x => if x ∈ A then 1 else 0) i) ≤
      ∑ _i : Fin 26, j := Finset.sum_le_sum (by intro i _; exact hbound i)
  rw [sum_windows] at hsum
  simp only [Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum
  norm_num at hsum
  omega

/-- A 13-site set whose windows contain at most seven sites has period two. -/
theorem thirteen_window_period2 (A : Finset (Fin 26)) (hA : A.card = 13)
    (hbound : ∀ i, windowSum (fun x => if x ∈ A then 1 else 0) i ≤ 7) :
    ∀ i, (i+2 ∈ A ↔ i ∈ A) := by
  apply constant_windows_membership_period2 A
  have hsum : (∑ i : Fin 26, windowSum (fun x => if x ∈ A then 1 else 0) i) =
      ∑ _i : Fin 26, (7 : ℕ) := by
    rw [sum_windows]
    simp [Finset.sum_ite_mem, hA]
  intro i
  exact (Finset.sum_eq_sum_iff_of_le (by intro i _; exact hbound i)).mp hsum i (Finset.mem_univ i)

/-- The only possible values for a row with zero or unit window slack. -/
theorem slack_cases {n j : ℕ} (hn : n ≤ 26) (hj : j ≤ 27)
    (hlow : 7*n ≤ 13*j) (hhigh : 13*j ≤ 7*n+1) :
    (13*j = 7*n ∧ (n = 0 ∨ n = 13 ∨ n = 26)) ∨
    (13*j = 7*n+1 ∧ (n = 11 ∨ n = 24)) := by
  interval_cases n <;> omega

/-- Three window bounds and budget 27 force total size at most 50;
at 50 the three nonnegative slacks add to one. -/
theorem total_slack {n₁ n₂ n₃ j₁ j₂ j₃ : ℕ}
    (h₁ : 7*n₁ ≤ 13*j₁) (h₂ : 7*n₂ ≤ 13*j₂) (h₃ : 7*n₃ ≤ 13*j₃)
    (hb : j₁+j₂+j₃ ≤ 27) :
    n₁+n₂+n₃ ≤ 50 ∧
    (50 ≤ n₁+n₂+n₃ → j₁+j₂+j₃ = 27 ∧
      (13*j₁ - 7*n₁) + (13*j₂ - 7*n₂) + (13*j₃ - 7*n₃) = 1) := by
  have hn : n₁+n₂+n₃ ≤ 50 := by omega
  refine ⟨hn, ?_⟩
  intro hl
  have hjs : j₁+j₂+j₃ = 27 := by omega
  have hns : n₁+n₂+n₃ = 50 := by omega
  refine ⟨hjs, ?_⟩
  omega

/-- Under tight slack, the 13- and 24-site cases contradict the
respective clean-set caps. The 13-site periodicity is an explicit input. -/
theorem tight_row_restrictions (A : Finset (Fin 26)) (j : ℕ)
    (hj : j ≤ 27) (hlow : 7*A.card ≤ 13*j) (hhigh : 13*j ≤ 7*A.card+1)
    (hperiod : A.card = 13 → j = 7 → ∀ i, (i+2 ∈ A ↔ i ∈ A))
    (hcap : ∀ s ⊆ A, Clean s → s.card ≤ j) :
    (13*j = 7*A.card ∧ (A.card = 0 ∨ A.card = 26)) ∨
      (13*j = 7*A.card+1 ∧ A.card = 11) := by
  have hsize : A.card ≤ 26 := by simpa using Finset.card_le_univ A
  have h13 : A.card ≠ 13 := by
    intro he
    have hj7 : j = 7 := by omega
    have hn : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s, hs, hcard, hclean⟩ := period2_contains_clean_eight A hn (hperiod he hj7)
    have := hcap s hs hclean
    have cases := slack_cases hsize hj hlow hhigh
    omega
  have h24 : A.card ≠ 24 := by
    intro he
    obtain ⟨s, hs, hcard, hclean⟩ := twenty_four_contains_clean A he
    have := hcap s hs hclean
    have cases := slack_cases hsize hj hlow hhigh
    omega
  have cases := slack_cases hsize hj hlow hhigh
  omega

/-- The projected 49-site estimate, conditional on the window bounds,
clean-set caps, and the periodicity forced by tight 13-site rows. -/
theorem projected_total_le_49 (A B D : Finset (Fin 26)) (j k l : ℕ)
    (hj : j+k+l ≤ 27)
    (ha : 7*A.card ≤ 13*j) (hb : 7*B.card ≤ 13*k) (hd : 7*D.card ≤ 13*l)
    (hpa : A.card = 13 → j = 7 → ∀ i, (i+2 ∈ A ↔ i ∈ A))
    (hpb : B.card = 13 → k = 7 → ∀ i, (i+2 ∈ B ↔ i ∈ B))
    (hpd : D.card = 13 → l = 7 → ∀ i, (i+2 ∈ D ↔ i ∈ D))
    (hca : ∀ s ⊆ A, Clean s → s.card ≤ j)
    (hcb : ∀ s ⊆ B, Clean s → s.card ≤ k)
    (hcd : ∀ s ⊆ D, Clean s → s.card ≤ l) :
    A.card+B.card+D.card ≤ 49 := by
  by_contra hlarge
  have hs := total_slack ha hb hd hj
  have htotal : A.card+B.card+D.card = 50 := by omega
  have hjs : j+k+l = 27 := (hs.2 (by omega)).1
  have hsa : 13*j ≤ 7*A.card+1 := by omega
  have hsb : 13*k ≤ 7*B.card+1 := by omega
  have hsd : 13*l ≤ 7*D.card+1 := by omega
  have ra := tight_row_restrictions A j (by omega) ha hsa hpa hca
  have rb := tight_row_restrictions B k (by omega) hb hsb hpb hcb
  have rd := tight_row_restrictions D l (by omega) hd hsd hpd hcd
  omega

/-- The pointwise window bounds themselves supply both the average inequalities
and the periodicity needed in the tight 13-site case. -/
theorem projected_total_le_49_of_windows (A B D : Finset (Fin 26)) (j k l : ℕ)
    (hj : j+k+l ≤ 27)
    (hwa : ∀ i, windowSum (fun x => if x ∈ A then 1 else 0) i ≤ j)
    (hwb : ∀ i, windowSum (fun x => if x ∈ B then 1 else 0) i ≤ k)
    (hwd : ∀ i, windowSum (fun x => if x ∈ D then 1 else 0) i ≤ l)
    (hca : ∀ s ⊆ A, Clean s → s.card ≤ j)
    (hcb : ∀ s ⊆ B, Clean s → s.card ≤ k)
    (hcd : ∀ s ⊆ D, Clean s → s.card ≤ l) :
    A.card+B.card+D.card ≤ 49 := by
  apply projected_total_le_49 A B D j k l hj
    (window_average_bound A j hwa) (window_average_bound B k hwb)
    (window_average_bound D l hwd)
  · intro hA hj7
    apply thirteen_window_period2 A hA
    simpa [hj7] using hwa
  · intro hB hk7
    apply thirteen_window_period2 B hB
    simpa [hk7] using hwb
  · intro hD hl7
    apply thirteen_window_period2 D hD
    simpa [hl7] using hwd
  · exact hca
  · exact hcb
  · exact hcd

/-- A subset of a clean set is clean. -/
theorem clean_mono {s t : Finset (Fin 26)} (h : Clean t) (hst : s ⊆ t) : Clean s := by
  intro x hx a ha b hb hxa hxab
  exact h x (hst hx) a ha b hb (hst hxa) (hst hxab)

/-- The clean-set cap controls every translated 14-window. -/
theorem window_bound_of_clean_cap (A : Finset (Fin 26)) (j : ℕ)
    (hcap : ∀ s ⊆ A, Clean s → s.card ≤ j) :
    ∀ i, windowSum (fun x => if x ∈ A then 1 else 0) i ≤ j := by
  intro i
  let w := window.image (fun x => x+i)
  have hw : Clean w := clean_translate window_check.2 i
  have hc := hcap (A ∩ w) Finset.inter_subset_left (clean_mono hw Finset.inter_subset_right)
  have heq : windowSum (fun x => if x ∈ A then 1 else 0) i = (A ∩ w).card := by
    let g : ℕ → Fin 26 := fun x => (⟨x % 26, by omega⟩ : Fin 26) + i
    have hinj : Set.InjOn g (Finset.range 14) := by
      intro a ha b hb he
      change (⟨a % 26, by omega⟩ : Fin 26) + i = ⟨b % 26, by omega⟩ + i at he
      have he' : (⟨a % 26, by omega⟩ : Fin 26) = ⟨b % 26, by omega⟩ := add_right_cancel he
      have he'' : a % 26 = b % 26 := congrArg Fin.val he'
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      omega
    have hs := Finset.sum_image (f := fun x : Fin 26 => if x ∈ A then (1 : ℕ) else 0) hinj
    have hweq : w = (Finset.range 14).image g := by
      simp only [w, window, Finset.image_image, Function.comp_def, g]
    calc
      windowSum (fun x => if x ∈ A then 1 else 0) i =
          ∑ x ∈ Finset.range 14, (if g x ∈ A then 1 else 0) := by
            unfold windowSum
            apply Finset.sum_congr rfl
            intro x hx
            have he : i + Fin.ofNat 26 x = g x := by
              change i + (⟨x % 26, by omega⟩ : Fin 26) = _
              exact add_comm _ _
            rw [he]
      _ = ∑ x ∈ w, (if x ∈ A then 1 else 0) := by rw [hweq]; exact hs.symm
      _ = (A ∩ w).card := by simp [Finset.sum_ite_mem, Finset.inter_comm]
  omega

/-- Three clean-set caps with total budget 27 bound the projected union by 49. -/
theorem projected_total_le_49_of_clean_caps (A B D : Finset (Fin 26)) (j k l : ℕ)
    (hj : j+k+l ≤ 27)
    (hca : ∀ s ⊆ A, Clean s → s.card ≤ j)
    (hcb : ∀ s ⊆ B, Clean s → s.card ≤ k)
    (hcd : ∀ s ⊆ D, Clean s → s.card ≤ l) :
    A.card+B.card+D.card ≤ 49 := by
  exact projected_total_le_49_of_windows A B D j k l hj
    (window_bound_of_clean_cap A j hca) (window_bound_of_clean_cap B k hcb)
    (window_bound_of_clean_cap D l hcd) hca hcb hcd

end ClassicalSchur.ProjectedWindow49
