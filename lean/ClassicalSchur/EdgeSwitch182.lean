/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.SevenColumnGeometry

/-!
# Edge choices in the 546-cycle

The switching argument and the selection criterion are from tasks 40 and 41
of `docs/classical-schur-s6/universal-obstruction.md`.
-/

namespace ClassicalSchur.EdgeSwitch182

open SevenColumnGeometry

/-- The directed edge of cyclic gap 182 starting at a site. -/
def next (x : Fin 546) : Fin 546 :=
  ⟨(x.val + 182) % 546, Nat.mod_lt _ (by decide)⟩

theorem column_next (x : Fin 546) : column (next x) = column x := by
  apply Fin.ext
  change (x.val + 182) % 546 % 182 = x.val % 182
  omega

theorem next_ne (x : Fin 546) : next x ≠ x := by
  intro h
  have hx := x.isLt
  have he := congrArg Fin.val h
  change (x.val + 182) % 546 = x.val at he
  omega

theorem next_next_next (x : Fin 546) : next (next (next x)) = x := by
  apply Fin.ext
  have hx := x.isLt
  change (((x.val + 182) % 546 + 182) % 546 + 182) % 546 = x.val
  omega

theorem same_column_next {x y : Fin 546} (h : column x = column y) (hne : x ≠ y) :
    next x = y ∨ next y = x := by
  have hx := x.isLt
  have hy := y.isLt
  have hn : x.val ≠ y.val := fun e => hne (Fin.ext e)
  rcases same_column_separation x y h with h | h | h | h | h
  all_goals first | contradiction | (left; apply Fin.ext; change (_ + 182) % 546 = _; omega) |
    (right; apply Fin.ext; change (_ + 182) % 546 = _; omega)

theorem next_next_ne (x : Fin 546) : next (next x) ≠ x := by
  intro h
  have he := congrArg next h
  rw [next_next_next] at he
  exact next_ne x he.symm

/-- All three sites in a single column. -/
theorem column_triple {x w : Fin 546} (h : column w = column x) :
    w = x ∨ w = next x ∨ w = next (next x) := by
  by_cases he : w = x
  · exact Or.inl he
  rcases same_column_next h.symm (Ne.symm he) with h' | h'
  · exact Or.inr (Or.inl h'.symm)
  · exact Or.inr (Or.inr (by rw [← h', next_next_next]))

/-- A column all of whose sites are marked. -/
def Full (V : Set (Fin 546)) (j : Fin 182) : Prop :=
  ∀ x, column x = j → x ∈ V

private def site (j : Fin 182) (i : Fin 3) : Fin 546 :=
  ⟨j.val + 182 * i.val, by have := j.isLt; have := i.isLt; omega⟩

private def layer (x : Fin 546) : Fin 3 :=
  ⟨x.val / 182, by have := x.isLt; omega⟩

private theorem column_site (j : Fin 182) (i : Fin 3) : column (site j i) = j := by
  apply Fin.ext
  have := j.isLt
  change (j.val + 182 * i.val) % 182 = j.val
  omega

private theorem layer_site (j : Fin 182) (i : Fin 3) : layer (site j i) = i := by
  apply Fin.ext
  have := j.isLt
  change (j.val + 182 * i.val) / 182 = i.val
  omega

private theorem site_column_layer (x : Fin 546) : site (column x) (layer x) = x := by
  apply Fin.ext
  change x.val % 182 + 182 * (x.val / 182) = x.val
  omega

/-- Every marked edge has a choice, and both choices occur among the lists
in each full column. -/
def Feasible (V : Set (Fin 546)) (allowed : Fin 546 → Bool → Prop) : Prop :=
  (∀ x ∈ V, next x ∈ V → ∃ b, allowed x b) ∧
    ∀ j, Full V j → ∀ b, ∃ x, column x = j ∧ allowed x b

/-- A choice at each marked edge which uses both colours in a full column. -/
def Selection (V : Set (Fin 546)) (allowed : Fin 546 → Bool → Prop)
    (choose : Fin 546 → Bool) : Prop :=
  (∀ x ∈ V, next x ∈ V → allowed x (choose x)) ∧
    ∀ j, Full V j → ∃ x y, column x = j ∧ column y = j ∧ choose x ≠ choose y

private theorem choose_three (marked : Fin 3 → Prop) (allowed : Fin 3 → Bool → Prop)
    (hnonempty : ∀ i, marked i → ∃ b, allowed i b)
    (hunion : (∀ i, marked i) → ∀ b, ∃ i, allowed i b) :
    ∃ pick : Fin 3 → Bool, (∀ i, marked i → allowed i (pick i)) ∧
      ((∀ i, marked i) → ∃ i j, pick i ≠ pick j) := by
  classical
  let pick : Fin 3 → Bool := fun i => if allowed i false then false else true
  have hp (i) (hi : marked i) : allowed i (pick i) := by
    by_cases hf : allowed i false
    · simp [pick, hf]
    · obtain ⟨b, hb⟩ := hnonempty i hi
      cases b <;> simp_all [pick]
  by_cases hall : ∀ i, marked i
  · by_cases hconst : ∀ i, pick i = pick 0
    · obtain ⟨i, hi⟩ := hunion hall (!pick 0)
      refine ⟨Function.update pick i (!pick 0), ?_, fun _ => ?_⟩
      · intro j hj
        by_cases hij : j = i
        · subst j
          simpa only [Function.update_self] using hi
        · simpa only [Function.update_of_ne hij] using hp j hj
      · have hne : i + 1 ≠ i := by fin_cases i <;> decide
        refine ⟨i, i + 1, ?_⟩
        rw [Function.update_self, Function.update_of_ne hne, hconst (i+1)]
        cases pick 0 <;> decide
    · push Not at hconst
      obtain ⟨i, hi⟩ := hconst
      exact ⟨pick, hp, fun _ => ⟨i, 0, hi⟩⟩
  · exact ⟨pick, hp, fun hm => (hall hm).elim⟩

/-- The local list conditions suffice to choose all the column edges
simultaneously, with no restriction on the marked subset. -/
theorem select_of_feasible {V : Set (Fin 546)} {allowed : Fin 546 → Bool → Prop}
    (h : Feasible V allowed) : ∃ choose, Selection V allowed choose := by
  classical
  have hj (j : Fin 182) :
      ∃ pick : Fin 3 → Bool,
        (∀ i, site j i ∈ V → next (site j i) ∈ V → allowed (site j i) (pick i)) ∧
        (Full V j → ∃ i k, pick i ≠ pick k) := by
    obtain ⟨pick, hp, hboth⟩ := choose_three
      (fun i => site j i ∈ V ∧ next (site j i) ∈ V)
      (fun i b => allowed (site j i) b)
      (fun i hi => h.1 _ hi.1 hi.2) (by
        intro hall b
        have hfull : Full V j := by
          intro x hx
          simpa only [← hx, site_column_layer] using (hall (layer x)).1
        obtain ⟨x, hx, ha⟩ := h.2 j hfull b
        refine ⟨layer x, ?_⟩
        simpa only [← hx, site_column_layer] using ha)
    exact ⟨pick, fun i hi hn => hp i ⟨hi, hn⟩, fun full => hboth
      (fun i => ⟨full _ (column_site j i), full _ ((column_next _).trans (column_site j i))⟩)⟩
  choose pick hp hboth using hj
  refine ⟨fun x => pick (column x) (layer x), ?_, ?_⟩
  · intro x hx hn
    simpa only [site_column_layer] using
      hp (column x) (layer x) (by rwa [site_column_layer]) (by rwa [site_column_layer])
  · intro j hj
    obtain ⟨i, k, hik⟩ := hboth j hj
    exact ⟨site j i, site j k, column_site j i, column_site j k,
      by simpa only [column_site, layer_site] using hik⟩

theorem feasible_of_selection {V : Set (Fin 546)} {allowed : Fin 546 → Bool → Prop}
    {choose : Fin 546 → Bool} (h : Selection V allowed choose) : Feasible V allowed := by
  refine ⟨fun x hx hn => ⟨choose x, h.1 x hx hn⟩, ?_⟩
  intro j hj b
  obtain ⟨x, y, hx, hy, hn⟩ := h.2 j hj
  by_cases he : choose x = b
  · exact ⟨x, hx, he ▸ h.1 x (hj x hx) (hj _ ((column_next x).trans hx))⟩
  · have hyb : choose y = b := by
      cases hbx : choose x <;> cases hby : choose y <;> cases b <;> simp_all
    exact ⟨y, hy, hyb ▸ h.1 y (hj y hy) (hj _ ((column_next y).trans hy))⟩

/-- Select one of two colours on each column edge. The base labels all
edges joining different columns. -/
def switched {κ : Type*} (base : Fin 546 → Fin 546 → κ) (palette : Bool → κ)
    (choose : Fin 546 → Bool) (x y : Fin 546) : κ :=
  if next x = y then palette (choose x)
  else if next y = x then palette (choose y)
  else base x y

@[simp] theorem switched_next {κ : Type*} (base : Fin 546 → Fin 546 → κ)
    (palette : Bool → κ) (choose : Fin 546 → Bool) (x : Fin 546) :
    switched base palette choose x (next x) = palette (choose x) := by simp [switched]

theorem switched_symm {κ : Type*} {base : Fin 546 → Fin 546 → κ}
    (hs : ∀ x y, base x y = base y x) (palette : Bool → κ) (choose : Fin 546 → Bool)
    (x y : Fin 546) : switched base palette choose x y = switched base palette choose y x := by
  by_cases h : next x = y
  · have hn : next y ≠ x := by subst y; exact next_next_ne x
    simp [switched, h, hn]
  · by_cases h' : next y = x
    · simp [switched, h, h']
    · simpa [switched, h, h'] using hs x y

theorem switched_of_diff {κ : Type*} (base : Fin 546 → Fin 546 → κ)
    (palette : Bool → κ) (choose : Fin 546 → Bool)
    {x y : Fin 546} (h : column x ≠ column y) :
    switched base palette choose x y = base x y := by
  have hx : next x ≠ y := fun e => h (by rw [← e, column_next])
  have hy : next y ≠ x := fun e => h (by rw [← e, column_next])
  simp [switched, hx, hy]

/-- A marked third vertex in a different column blocks an edge colour
exactly when both ordinary edges carry that colour. -/
def Allowed {κ : Type*} (V : Set (Fin 546)) (base : Fin 546 → Fin 546 → κ)
    (palette : Bool → κ) (x : Fin 546) (b : Bool) : Prop :=
  ∀ z ∈ V, column z ≠ column x →
    ¬ (base x z = palette b ∧ base (next x) z = palette b)

def TriangleFree {κ : Type*} (V : Set (Fin 546)) (edge : Fin 546 → Fin 546 → κ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → y ≠ z → x ≠ z →
    ¬ (edge x y = edge y z ∧ edge x y = edge x z)

/-- No monochromatic triangle consisting solely of edges between distinct columns. -/
def BetweenColumnsFree {κ : Type*} (V : Set (Fin 546)) (base : Fin 546 → Fin 546 → κ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, column x ≠ column y → column y ≠ column z →
    column x ≠ column z → ¬ (base x y = base y z ∧ base x y = base x z)

/-- Local choices and avoidance of ordinary triangles suffice for the
switched graph to have no monochromatic triangle. -/
theorem triangleFree_of_selection {κ : Type*} {V : Set (Fin 546)}
    {base : Fin 546 → Fin 546 → κ} {palette : Bool → κ} {choose : Fin 546 → Bool}
    (hs : ∀ x y, base x y = base y x) (hp : Function.Injective palette)
    (hordinary : BetweenColumnsFree V base) (hselect : Selection V (Allowed V base palette) choose) :
    TriangleFree V (switched base palette choose) := by
  let edge := switched base palette choose
  have hsym : ∀ x y, edge x y = edge y x := switched_symm hs palette choose
  have hnext (x : Fin 546) : edge x (next x) = palette (choose x) :=
    switched_next base palette choose x
  have hdiff {x y : Fin 546} (h : column x ≠ column y) : edge x y = base x y :=
    switched_of_diff base palette choose h
  have htwo {x y z : Fin 546} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
      (hxy : x ≠ y) (hcol : column x = column y) (hzcol : column z ≠ column x)
      {k : κ} (hexy : edge x y = k) (hexz : edge x z = k) (heyz : edge y z = k) : False := by
    rw [hdiff (Ne.symm hzcol)] at hexz
    rw [hdiff (show column y ≠ column z by rw [← hcol]; exact Ne.symm hzcol)] at heyz
    rcases same_column_next hcol hxy with hn | hn
    · subst y
      rw [hnext] at hexy
      rw [← hexy] at hexz heyz
      exact hselect.1 x hx hy z hz hzcol ⟨hexz, heyz⟩
    · subst x
      rw [hsym, hnext] at hexy
      rw [← hexy] at hexz heyz
      exact hselect.1 y hy hx z hz (by simpa only [column_next] using hzcol) ⟨heyz, hexz⟩
  have hthree {x : Fin 546} (hx : x ∈ V) (hy : next x ∈ V) (hz : next (next x) ∈ V)
      {k : κ} (he0 : edge x (next x) = k) (he1 : edge (next x) (next (next x)) = k)
      (he2 : edge (next (next x)) x = k) : False := by
    have hfull : Full V (column x) := by
      intro w hw
      rcases column_triple hw with rfl | rfl | rfl <;> assumption
    have he2' := hnext (next (next x))
    rw [next_next_next] at he2'
    rw [he2'] at he2
    rw [hnext] at he0 he1
    have hconstant (w : Fin 546) (hw : column w = column x) : palette (choose w) = k := by
      rcases column_triple hw with rfl | rfl | rfl
      · exact he0
      · exact he1
      · exact he2
    obtain ⟨u, v, hu, hv, hne⟩ := hselect.2 _ hfull
    exact hne (hp ((hconstant u hu).trans (hconstant v hv).symm))
  intro x hx y hy z hz hxy hyz hxz ⟨h₁, h₂⟩
  change edge x y = edge y z at h₁
  change edge x y = edge x z at h₂
  by_cases hcxy : column x = column y
  · by_cases hcxz : column x = column z
    · rcases column_triple hcxy.symm with he | he | he
      · exact hxy he.symm
      · subst y
        rcases column_triple hcxz.symm with he | he | he
        · exact hxz he.symm
        · exact hyz he.symm
        · subst z
          exact hthree hx hy hz rfl h₁.symm ((hsym _ _).trans h₂.symm)
      · subst y
        rcases column_triple hcxz.symm with he | he | he
        · exact hxz he.symm
        · subst z
          exact hthree hx hz hy h₂.symm ((hsym _ _).trans h₁.symm) (hsym _ _)
        · exact hyz he.symm
    · exact htwo hx hy hz hxy hcxy (Ne.symm hcxz) rfl h₂.symm h₁.symm
  · by_cases hcyz : column y = column z
    · exact htwo hy hz hx hyz hcyz hcxy h₁.symm (hsym _ _) ((hsym _ _).trans h₂.symm)
    · by_cases hcxz : column x = column z
      · exact htwo hx hz hy hxz hcxz (Ne.symm hcxy) h₂.symm rfl ((hsym _ _).trans h₁.symm)
      · rw [hdiff hcxy, hdiff hcyz] at h₁
        rw [hdiff hcxy, hdiff hcxz] at h₂
        exact hordinary x hx y hy z hz hcxy hcyz hcxz ⟨h₁, h₂⟩

/-- Triangle avoidance forces every selected edge to be on its local list
and forces each full column to use both colours. -/
theorem selection_of_triangleFree {κ : Type*} {V : Set (Fin 546)}
    {base : Fin 546 → Fin 546 → κ} {palette : Bool → κ} {choose : Fin 546 → Bool}
    (hfree : TriangleFree V (switched base palette choose)) :
    Selection V (Allowed V base palette) choose := by
  refine ⟨?_, ?_⟩
  · intro x hx hn z hz hzcol ⟨hxz, hnz⟩
    have hxc : column x ≠ column z := Ne.symm hzcol
    have hnc : column (next x) ≠ column z := by rwa [column_next]
    apply hfree x hx (next x) hn z hz (Ne.symm (next_ne x))
      (fun h => hnc (congrArg column h)) (fun h => hxc (congrArg column h))
    rw [switched_next, switched_of_diff base palette choose hxc,
      switched_of_diff base palette choose hnc, hxz, hnz]
    exact ⟨rfl, rfl⟩
  · intro j hj
    by_contra! h
    let x := representative j
    have hx : column x = j := column_representative j
    have hy := (column_next x).trans hx
    have hz := (column_next (next x)).trans hy
    apply hfree x (hj _ hx) (next x) (hj _ hy) (next (next x)) (hj _ hz)
      (Ne.symm (next_ne x)) (Ne.symm (next_ne (next x))) (Ne.symm (next_next_ne x))
    have he : next (next (next x)) = x := next_next_next x
    have he' : next x ≠ next (next x) := Ne.symm (next_ne (next x))
    rw [switched_next, switched_next, switched, ite_eq_right he', ite_eq_left he]
    exact ⟨congrArg palette (h x (next x) hx hy), congrArg palette (h x (next (next x)) hx hz)⟩

/-- Exact local selection on the marked subset after the ordinary triangles
have been excluded. -/
theorem local_selection_criterion {κ : Type*} {V : Set (Fin 546)}
    {base : Fin 546 → Fin 546 → κ} {palette : Bool → κ}
    (hs : ∀ x y, base x y = base y x) (hp : Function.Injective palette)
    (hordinary : BetweenColumnsFree V base) :
    (∃ choose, TriangleFree V (switched base palette choose)) ↔ Feasible V (Allowed V base palette) :=
  ⟨fun ⟨_, h⟩ => feasible_of_selection (selection_of_triangleFree h),
    fun h => let ⟨choose, hchoose⟩ := select_of_feasible h
      ⟨choose, triangleFree_of_selection hs hp hordinary hchoose⟩⟩

/-- If both uniform views avoid monochromatic triangles outside full
columns, all marked vertices can be retained by switching column edges. -/
theorem switch_of_paired_views {κ : Type*} {V : Set (Fin 546)}
    {base : Fin 546 → Fin 546 → κ} {palette : Bool → κ}
    (hs : ∀ x y, base x y = base y x) (hp : Function.Injective palette)
    (hviews : ∀ b x, x ∈ V → ∀ y, y ∈ V → ∀ z, z ∈ V →
      x ≠ y → y ≠ z → x ≠ z → column x ≠ column z →
      ¬ (switched base palette (fun _ => b) x y = switched base palette (fun _ => b) y z ∧
        switched base palette (fun _ => b) x y = switched base palette (fun _ => b) x z)) :
    ∃ choose, TriangleFree V (switched base palette choose) := by
  have hordinary : BetweenColumnsFree V base := by
    intro x hx y hy z hz hxy hyz hxz
    have h := hviews false x hx y hy z hz (fun e => hxy (congrArg column e))
      (fun e => hyz (congrArg column e)) (fun e => hxz (congrArg column e)) hxz
    simpa only [switched_of_diff base palette _ hxy, switched_of_diff base palette _ hyz,
      switched_of_diff base palette _ hxz] using h
  apply (local_selection_criterion hs hp hordinary).2
  have ha (x : Fin 546) (hx : x ∈ V) (hn : next x ∈ V) (b : Bool) :
      Allowed V base palette x b := by
    intro z hz hc ⟨h₁, h₂⟩
    have hnc : column (next x) ≠ column z := by rw [column_next]; exact Ne.symm hc
    apply hviews b x hx (next x) hn z hz (Ne.symm (next_ne x))
      (fun e => hnc (congrArg column e)) (fun e => hc (congrArg column e).symm) (Ne.symm hc)
    rw [switched_next, switched_of_diff base palette _ (Ne.symm hc),
      switched_of_diff base palette _ hnc, h₁, h₂]
    exact ⟨rfl, rfl⟩
  exact ⟨fun x hx hn => ⟨false, ha x hx hn false⟩, fun j hj b =>
    ⟨representative j, column_representative j, ha _ (hj _ (column_representative j))
      (hj _ ((column_next _).trans (column_representative j))) b⟩⟩

end ClassicalSchur.EdgeSwitch182
