/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Std

/-!
# Local degree bounds on the 546-cycle

A list of offsets can meet every edge of the link of a colour. Removing those
offsets leaves a clique on the other colours. If the resulting bound is sharp,
every listed translate must occur at every vertex. Summing the translates then
gives a divisibility test.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

abbrev Colour := Fin 5
abbrev Colouring := Nat → Colour

def shift (x d : Nat) : Nat := (x + d) % 546
def gap (x y : Nat) : Nat := (y + 546 - x) % 546
def pos (d : Nat) : Prop := 0 < d ∧ d < 546

theorem gap_pos {x y : Nat} (hx : x < 546) (hy : y < 546) (ne : x ≠ y) : pos (gap x y) := by
  unfold gap pos
  omega

theorem shift_gap {x y : Nat} (hx : x < 546) (hy : y < 546) : shift x (gap x y) = y := by
  unfold shift gap
  omega

theorem gap_shift {x d : Nat} (hx : x < 546) (hd : d < 546) : gap x (shift x d) = d := by
  unfold gap shift
  omega

theorem gap_gap {h x y : Nat} (hh : h < 546) (hx : x < 546) (hy : y < 546) :
    gap (gap h x) (gap h y) = gap x y := by
  unfold gap
  omega

/-- No edge at zero is used. -/
structure Clique (c : Colouring) (A : List Colour) (X : List Nat) : Prop where
  nd : X.Nodup
  small : ∀ x ∈ X, x < 546
  edge : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c (gap x y) ∈ A

def Bound (c : Colouring) (A : List Colour) (n : Nat) : Prop :=
  ∀ X, Clique c A X → X.length ≤ n

/-- The link graph of the colour `i` at the origin. -/
def Link (c : Colouring) (i : Colour) (x y : Nat) : Prop :=
  pos x ∧ pos y ∧ x ≠ y ∧ c x = i ∧ c y = i ∧ c (gap x y) = i

def Cover (c : Colouring) (i : Colour) (D : List Nat) : Prop :=
  ∀ x y, Link c i x y → x ∈ D ∨ y ∈ D

def Clean (c : Colouring) (i : Colour) : Prop := Cover c i []

variable {c : Colouring} {i : Colour} {A : List Colour} {X Y : List Nat}
  {h x y : Nat}

/-- A subset with at least as many elements contains every point. -/
theorem saturated {α : Type} [DecidableEq α] {L M : List α}
    (nd : L.Nodup) (sub : L ⊆ M) (n : M.length ≤ L.length) : M ⊆ L := by
  intro a ha
  by_cases h : a ∈ L
  · exact h
  have s : L ⊆ M.erase a := by
    intro b hb
    exact (List.mem_erase_of_ne (by intro e; exact h (e ▸ hb))).mpr (sub hb)
  have := nd.length_le_of_subset s
  rw [List.length_erase_of_mem ha] at this
  have := List.length_pos_of_mem ha
  omega

theorem mapND {α β : Type} {L : List α} (nd : L.Nodup) (f : α → β)
    (inj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,hb,e⟩ := List.mem_map.mp h
      exact ha (inj b (by simp [hb]) a (by simp) e ▸ hb)
    · exact ih hd (fun u hu v hv => inj u (by simp [hu]) v (by simp [hv]))

private theorem sum_shift (X : List Nat) (d : Nat) :
    (X.map (shift · d)).sum % 546 = (X.sum + X.length * d) % 546 := by
  induction X with
  | nil => simp
  | cons a X ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, shift] at *
    omega

theorem card_step {d : Nat} (nd : X.Nodup) (small : ∀ v ∈ X, v < 546)
    (closed : ∀ v ∈ X, shift v d ∈ X) : X.length * d % 546 = 0 := by
  have nd' : (X.map (shift · d)).Nodup := mapND nd _ (by
    intro a ha b hb e
    have := small a ha
    have := small b hb
    simp only [shift] at e
    omega)
  have sub : X.map (shift · d) ⊆ X := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact closed u hu
  have perm := (List.perm_ext_iff_of_nodup nd' nd).mpr
    (fun _ => ⟨fun h => sub h, fun h => saturated nd' sub (by simp) h⟩)
  have he := sum_shift X d
  rw [perm.sum_nat] at he
  omega

theorem splitLength {α : Type} (L : List α) (p : α → Bool) :
    L.length = (L.filter p).length + (L.filter fun x => !(p x)).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases e : p a <;> simp [e] <;> omega

def nbr (c : Colouring) (X : List Nat) (h : Nat) (i : Colour) :=
  (X.erase h).filter fun x => decide (c (gap h x) = i)

theorem mem_nbr (nd : X.Nodup) :
    x ∈ nbr c X h i ↔ x ∈ X ∧ h ≠ x ∧ c (gap h x) = i := by
  simp only [nbr, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hx,e⟩
    exact ⟨List.mem_of_mem_erase hx, fun he => nd.not_mem_erase (a := h) (he ▸ hx), e⟩
  · rintro ⟨hx,ne,e⟩
    exact ⟨(List.mem_erase_of_ne ne.symm).mpr hx,e⟩

theorem nbr_nd (nd : X.Nodup) : (nbr c X h i).Nodup :=
  List.filter_sublist.nodup (nd.erase _)

theorem link_of_nbr (cl : Clique c A X) (hh : h ∈ X)
    (hx : x ∈ nbr c X h i) (hy : y ∈ nbr c X h i) (ne : x ≠ y)
    (e : c (gap x y) = i) : Link c i (gap h x) (gap h y) := by
  obtain ⟨mx,nx,ex⟩ := (mem_nbr cl.nd).mp hx
  obtain ⟨my,ny,ey⟩ := (mem_nbr cl.nd).mp hy
  have h₀ := cl.small h hh
  have h₁ := cl.small x mx
  have h₂ := cl.small y my
  exact ⟨gap_pos h₀ h₁ nx, gap_pos h₀ h₂ ny,
    fun eq => ne (by rw [← shift_gap h₀ h₁, eq, shift_gap h₀ h₂]), ex,ey,
    by rwa [gap_gap h₀ h₁ h₂]⟩

/-- A part of a neighbourhood containing no edge of the link. -/
theorem omit_colour {B : List Colour} (cl : Clique c A X) (hh : h ∈ X)
    (nd : Y.Nodup) (sub : Y ⊆ nbr c X h i)
    (rest : ∀ j ∈ A, j ≠ i → j ∈ B)
    (free : ∀ x ∈ Y, ∀ y ∈ Y, Link c i (gap h x) (gap h y) → False) :
    Clique c B Y := by
  have incl : Y ⊆ X := fun {_} m => ((mem_nbr cl.nd).mp (sub m)).1
  refine ⟨nd,fun v hv => cl.small _ (incl hv),?_⟩
  intro x hx y hy ne
  apply rest _ (cl.edge _ (incl hx) _ (incl hy) ne)
  exact fun e => free x hx y hy (link_of_nbr cl hh (sub hx) (sub hy) ne e)

theorem quota {D : List Nat} (cl : Clique c A X) (hh : h ∈ X)
    (nd : Y.Nodup) (sub : Y ⊆ X) (hit : ∀ x ∈ Y, gap h x ∈ D) :
    Y.length ≤ D.length ∧ (D.length ≤ Y.length → ∀ d ∈ D, shift h d ∈ X) := by
  have eq (v : Nat) (hv : v ∈ Y) := shift_gap (cl.small h hh) (cl.small v (sub hv))
  have dn := mapND nd (gap h) (fun u hu v hv e => by rw [← eq u hu,e,eq v hv])
  have incl : Y.map (gap h) ⊆ D := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact hit u hu
  refine ⟨by simpa using dn.length_le_of_subset incl, ?_⟩
  intro le d hd
  obtain ⟨u,hu,he⟩ := List.mem_map.mp (saturated dn incl (by simpa using le) hd)
  rw [← he, eq u hu]
  exact sub hu

theorem covered_degree {D : List Nat} {B : List Colour} {n : Nat}
    (cl : Clique c A X) (hh : h ∈ X) (cover : Cover c i D)
    (rest : ∀ j ∈ A, j ≠ i → j ∈ B) (bound : Bound c B n) :
    (nbr c X h i).length ≤ D.length + n ∧
      (D.length + n ≤ (nbr c X h i).length → ∀ d ∈ D, shift h d ∈ X) := by
  let p := fun x => decide (gap h x ∈ D)
  have nd := nbr_nd (c := c) (h := h) (i := i) cl.nd
  have left := quota (D := D) cl hh ((List.filter_sublist (p := p)).nodup nd)
    (fun {_} hx => ((mem_nbr cl.nd).mp (List.mem_filter.mp hx).1).1)
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have right := bound _ (omit_colour cl hh (List.filter_sublist.nodup nd)
    (show (nbr c X h i).filter (fun x => !(p x)) ⊆ nbr c X h i from List.filter_sublist.subset)
    rest (by
      intro x hx y hy e
      rcases cover _ _ e with m | m
      · have := (List.mem_filter.mp hx).2
        simp [p,m] at this
      · have := (List.mem_filter.mp hy).2
        simp [p,m] at this))
  have := splitLength (nbr c X h i) p
  exact ⟨by omega,fun h => left.2 (by omega)⟩

theorem empty_bound (c : Colouring) : Bound c [] 1 := by
  rintro (_ | ⟨x,_ | ⟨y,Y⟩⟩) cl
  · decide
  · simp
  · have ne : x ≠ y := fun e => (List.nodup_cons.mp cl.nd).1 (by simp [e])
    have := cl.edge x (by simp) y (by simp) ne
    simp at this

theorem one_bound {D : List Nat} (cov : Cover c i D) :
    Bound c [i] (2 + D.length) := by
  intro X cl
  cases X with
  | nil => simp
  | cons h X =>
    have b := (covered_degree cl (by simp : h ∈ h :: X) cov
      (by simp) (empty_bound c)).1
    have e : nbr c (h :: X) h i = X := by
      rw [nbr, List.erase_cons_head]
      apply List.filter_eq_self.mpr
      intro x hx
      have ne : h ≠ x := fun e => (List.nodup_cons.mp cl.nd).1 (e ▸ hx)
      exact decide_eq_true (List.mem_singleton.mp (cl.edge _ (by simp) _ (by simp [hx]) ne))
    rw [e] at b
    simp only [List.length_cons]
    omega

private theorem sum_max {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum ∧
      ((L.map g).sum ≤ (L.map f).sum → ∀ a ∈ L, g a ≤ f a) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨le,sat⟩ := ih (fun b hb => h b (by simp [hb]))
    have := h a (by simp)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega,?_⟩
    intro he b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact sat (by omega) b hb

private theorem add_point {α : Type} (L : List α) (mark : α → Nat → Bool)
    (x : Nat) (X : List Nat) :
    (L.map fun a => ((x :: X).filter (mark a)).length).sum =
      (L.filter (fun a => mark a x)).length + (L.map fun a => (X.filter (mark a)).length).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    cases e : mark a x <;> simp [e] <;> omega

/-- Count a cover, retaining equality in each individual estimate. -/
theorem count_cover {α : Type} (L : List α) (X : List Nat)
    (mark : α → Nat → Bool) (cost : α → Nat)
    (covers : ∀ x ∈ X, ∃ a ∈ L, mark a x = true)
    (limited : ∀ a ∈ L, (X.filter (mark a)).length ≤ cost a) :
    X.length ≤ (L.map cost).sum ∧
    ((L.map cost).sum ≤ X.length → ∀ a ∈ L, cost a ≤ (X.filter (mark a)).length) := by
  have h : X.length ≤ (L.map fun a => (X.filter (mark a)).length).sum := by
    clear limited
    induction X with
    | nil => simp
    | cons x X ih =>
      obtain ⟨a,ha,he⟩ := covers x (by simp)
      have := List.length_pos_of_mem (List.mem_filter.mpr ⟨ha,he⟩ :
        a ∈ L.filter (fun a => mark a x))
      have := ih (fun y hy => covers y (by simp [hy]))
      rw [List.length_cons, add_point]
      omega
  obtain ⟨le,sat⟩ := sum_max L (fun a => (X.filter (mark a)).length) cost limited
  exact ⟨Nat.le_trans h le, fun e => sat (Nat.le_trans e h)⟩

/-- Two-colour counting, also allowing an empty second palette. -/
theorem at_vertex {B : List Colour} (cl : Clique c (i :: B) X) (hh : h ∈ X)
    (m : Nat) (other : ∀ j ∈ B, (nbr c X h j).length ≤ m) :
    X.length ≤ 1 + (nbr c X h i).length + B.length * m := by
  let p := fun x => decide (c (gap h x) = i)
  let Z := (X.erase h).filter (fun x => !(p x))
  have k := (count_cover B Z (fun j x => decide (c (gap h x) = j)) (fun _ => m) (by
    intro x hx
    obtain ⟨hx,he⟩ := List.mem_filter.mp hx
    have ne : h ≠ x := fun e => cl.nd.not_mem_erase (a := h) (e ▸ hx)
    have hcol := cl.edge h hh x (List.mem_of_mem_erase hx) ne
    exact ⟨_, (List.mem_cons.mp hcol).resolve_left (by simp [p] at he; exact he),
      by exact decide_eq_true rfl⟩) (by
    intro j hj
    exact Nat.le_trans (List.Sublist.length_le (List.filter_sublist.filter _)) (other j hj))).1
  rw [List.map_const', List.sum_replicate_nat] at k
  have e := splitLength (X.erase h) p
  rw [List.length_erase_of_mem hh] at e
  change X.length - 1 = (nbr c X h i).length + Z.length at e
  omega

end ClassicalSchur.ThreeSplit.Cycle
