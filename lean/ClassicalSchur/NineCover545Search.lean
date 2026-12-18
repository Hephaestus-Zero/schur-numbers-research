import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Bounded hitting sets

Branch on the first selected member of a shortest outstanding row. Each later
branch excludes all earlier alternatives. A successful leaf must contain a
listed test. This certifies only necessity, even with the search discharged.
-/

namespace ClassicalSchur.NineCover545

abbrev Rows := List (List ℕ)

def Hits (S : Finset ℕ) (rows : Rows) : Prop :=
  ∀ r ∈ rows, ∃ i ∈ S, i ∈ r

def shortest (r : List ℕ) (rs : Rows) : List ℕ :=
  rs.foldl (fun a b => if a.length ≤ b.length then a else b) r

private theorem hits_shortest {S : Finset ℕ} {rs : Rows} {r : List ℕ}
    (h : Hits S (r :: rs)) : ∃ i ∈ S, i ∈ shortest r rs := by
  induction rs generalizing r with
  | nil => exact h r (by simp)
  | cons b rs ih =>
    unfold shortest
    rw [List.foldl_cons]
    apply ih
    intro t ht
    apply h
    simp only [List.mem_cons] at ht ⊢
    split at ht <;> grind

/-- Enumerate each choice alongside the alternatives already skipped. -/
def branches : List ℕ → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | i :: is, prev => (i, prev) :: branches is (i :: prev)

private theorem first_branch {S : Finset ℕ} {r prev : List ℕ}
    (h : ∃ i ∈ S, i ∈ r) (hp : ∀ j ∈ S, j ∉ prev) :
    ∃ p ∈ branches r prev, p.1 ∈ S ∧ ∀ j ∈ S, j ∉ p.2 := by
  induction r generalizing prev with
  | nil => simp at h
  | cons i is ih =>
    by_cases hi : i ∈ S
    · exact ⟨(i, prev), by simp [branches], hi, hp⟩
    · obtain ⟨x, hx, hx'⟩ := h
      have hxs : x ∈ is := (List.mem_cons.mp hx').resolve_left (by grind)
      obtain ⟨p, hmem, hrest⟩ := ih (prev := i :: prev) ⟨x, hx, hxs⟩ (by grind)
      exact ⟨p, by simp [branches, hmem], hrest⟩

def residual (rs : Rows) (p : ℕ × List ℕ) : Rows :=
  (rs.filter (fun r => p.1 ∉ r)).map fun r => r.filter (fun i => i ∉ p.2)

private theorem residual_hits {S : Finset ℕ} {rs : Rows} {p : ℕ × List ℕ}
    (h : Hits S rs) (hp : ∀ j ∈ S, j ∉ p.2) :
    Hits (S.erase p.1) (residual rs p) := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  simp only [List.mem_filter, decide_eq_true_eq] at ht
  obtain ⟨x, hx, hxt⟩ := h t ht.1
  exact ⟨x, Finset.mem_erase.mpr ⟨by grind, hx⟩, List.mem_filter.mpr ⟨hxt, by simp [hp x hx]⟩⟩

def check (targets : Rows) : ℕ → List ℕ → Rows → Bool
  | _, picked, [] => targets.any fun t => t.all fun i => i ∈ picked
  | 0, _, _ :: _ => true
  | k+1, picked, r :: rs =>
    (branches (shortest r rs) []).all fun p =>
      check targets k (p.1 :: picked) (residual (r :: rs) p)

theorem check_sound {targets rs : Rows} {k : ℕ} {picked : List ℕ} {S : Finset ℕ}
    (hc : check targets k picked rs = true) (h : Hits S rs) (hk : S.card ≤ k) :
    ∃ t ∈ targets, t.toFinset ⊆ picked.toFinset ∪ S := by
  induction k generalizing picked rs S with
  | _ =>
    cases rs with
    | nil =>
      simp only [check, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      obtain ⟨t, ht, hsub⟩ := hc
      exact ⟨t, ht, fun x hx => Finset.mem_union_left _ (List.mem_toFinset.mpr
        (hsub x (List.mem_toFinset.mp hx)))⟩
    | cons r rs =>
      obtain ⟨p, hp, hi, hprev⟩ := first_branch (hits_shortest h) (prev := []) (by simp)
      first
      | have : 0 < S.card := Finset.card_pos.mpr ⟨_, hi⟩
        omega
      | rename_i k ih
        rw [check] at hc
        obtain ⟨t, ht, hsub⟩ := ih (List.all_eq_true.mp hc p hp) (residual_hits h hprev)
          (by rw [Finset.card_erase_of_mem hi]; omega)
        refine ⟨t, ht, fun x hx => ?_⟩
        have hx' := hsub hx
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_erase] at hx' ⊢
        grind

end ClassicalSchur.NineCover545
