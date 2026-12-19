/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.MixedPairCore
import ClassicalSchur.ObstructionClosure546

/-!
# Covering exact triangle cores at 546

This is the enumeration in `research/five-split-strengthening/cores.py` before
quotienting by units or renaming colours. It works with the original support.
A colour's core consists of exactly its unsigned labels used in monochromatic
triangles. The membership theorem below retains this exactness, since the
cyclic graph checks forbid extra triangles on labels outside the cores.
-/
namespace ClassicalSchur.ThreeSplit
open MixedPairCore ObstructionClosure546

def Label (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 273

/-- The unsigned nonzero distances of a triangle of the 546-cycle, with
repetitions allowed. The individual label bounds are imposed separately. -/
def Tri (x y z : Nat) : Prop :=
  x + y = z ∨ y + z = x ∨ z + x = y ∨ x + y + z = 546

variable {α : Type} [DecidableEq α]

def InCore (d : Nat → α) (i : α) (x : Nat) : Prop :=
  Label x ∧ d x = i ∧ ∃ y z, Label y ∧ Label z ∧ d y = i ∧ d z = i ∧ Tri x y z

/-- Applied in all three orders, this says that at least two occurrences in
each monochromatic triangle are in the support. -/
def Covers (d : Nat → α) (S : List Nat) : Prop :=
  ∀ x y z, Label x → Label y → Label z → d x = d y → d y = d z → Tri x y z →
    x ∈ S ∨ y ∈ S

theorem covers_of_available {c d : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    (hd : ∀ x, Label x → Available 546 c x (d x))
    {S : List Nat} (hS : mixedLabels c ⊆ S) : Covers d S := by
  intro x y z hx hy hz hxy hyz ht
  have both {a : Nat} (ha : Label a) (ha' : a ∉ S) : c a = c (546-a) := by
    by_cases e : a = 273
    · subst a; rfl
    apply Classical.byContradiction
    intro h
    exact ha' (hS (mem_mixedLabels.mpr ⟨ha.1, by have := ha.2; omega, h⟩))
  by_cases hs : x ∈ S
  · exact Or.inl hs
  by_cases hs' : y ∈ S
  · exact Or.inr hs'
  have ex := both hx hs
  have ey := both hy hs'
  have ax := hd x hx
  have ay := hd y hy
  have az := hd z hz
  rw [hxy] at ax
  rw [← hyz] at az
  unfold Label at hx hy hz
  exfalso
  rcases ht with h | h | h | h
  · exact no_lifted hc (by omega) (by omega) (by omega)
      (by rw [h, Nat.mod_eq_of_lt (by omega)]) ax ay az (.inl ⟨ex,ey⟩)
  · exact no_lifted hc (by omega) (by omega) (by omega)
      (by rw [h, Nat.mod_eq_of_lt (by omega)]) ay az ax (.inr (.inl ⟨ey,ex⟩))
  · exact no_lifted hc (by omega) (by omega) (by omega)
      (by rw [h, Nat.mod_eq_of_lt (by omega)]) az ax ay (.inr (.inr ⟨ex,ey⟩))
  · have az' : Available 546 c (546-z) (d y) :=
      ⟨az.1, by rw [show 546-(546-z) = z by omega]; exact az.2.symm⟩
    exact no_lifted hc (by omega) (by omega) (by omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega) ax ay az' (.inl ⟨ex,ey⟩)

/-- Both folded sums and absolute differences of labels, excluding zero. -/
def thirds (P : List Nat) : List Nat :=
  ((P.flatMap fun y => P.flatMap fun z => [rep 546 (y+z), y-z, z-y]).filter
    (fun x => decide (1 ≤ x ∧ x ≤ 273))).eraseDups

theorem mem_thirds {P : List Nat} {x : Nat} :
    x ∈ thirds P ↔ Label x ∧ ∃ y ∈ P, ∃ z ∈ P, Tri x y z := by
  simp only [thirds, List.mem_eraseDups, List.mem_filter, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq, Label, rep, Tri]
  constructor
  · rintro ⟨⟨y, hy, z, hz, h⟩, hx⟩
    exact ⟨hx, y, hy, z, hz, by omega⟩
  · rintro ⟨hx, y, hy, z, hz, h⟩
    exact ⟨⟨y, hy, z, hz, by omega⟩, hx⟩

/-- List of sublists, including the empty block. -/
def choices : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => choices xs ++ (choices xs).map (x :: ·)

theorem filter_mem_choices (xs : List Nat) (f : Nat → Bool) :
    xs.filter f ∈ choices xs := by
  induction xs with
  | nil => simp [choices]
  | cons x xs ih =>
    rw [choices, List.mem_append, List.filter_cons]
    split
    · exact Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · exact Or.inl ih

def block (S : List Nat) (d : Nat → α) (i : α) : List Nat :=
  S.filter (fun x => decide (d x = i))

theorem mem_block {S : List Nat} {d : Nat → α} {i : α} {x : Nat} :
    x ∈ block S d i ↔ x ∈ S ∧ d x = i := by simp [block]

def outside (S P : List Nat) : List Nat :=
  (thirds P).filter (fun x => decide (x ∉ S))

def validExtras (P E : List Nat) : Bool :=
  (thirds E).all fun x => decide (x ∉ P ++ E)

def core (P E : List Nat) : List Nat :=
  E ++ P.filter (fun x => (thirds (P ++ E)).contains x)

def candidates (S P : List Nat) : List (List Nat) :=
  ((choices (outside S P)).filter (validExtras P)).map (core P)

/-- The possible extra labels in this colour that the actual colouring uses. -/
private def extra (S : List Nat) (d : Nat → α) (i : α) :=
  block (outside S (block S d i)) d i

private theorem mem_extra {S : List Nat} {d : Nat → α} {i : α} {x : Nat} :
    x ∈ extra S d i ↔ x ∈ thirds (block S d i) ∧ x ∉ S ∧ d x = i := by
  simp only [extra, mem_block, outside, List.mem_filter, decide_eq_true_eq, and_assoc]

private theorem core_mem_join {S : List Nat} {d : Nat → α} {i : α} {x : Nat}
    (h : Covers d S) (hx : InCore d i x) : x ∈ block S d i ++ extra S d i := by
  obtain ⟨hxl, hxi, y, z, hy, hz, hyi, hzi, ht⟩ := hx
  rw [List.mem_append, mem_block, mem_extra]
  by_cases hs : x ∈ S
  · exact .inl ⟨hs, hxi⟩
  have ys := (h x y z hxl hy hz (hxi.trans hyi.symm) (hyi.trans hzi.symm) ht).resolve_left hs
  have zs := (h x z y hxl hz hy (hxi.trans hzi.symm) (hzi.trans hyi.symm)
    (by unfold Tri at *; omega)).resolve_left hs
  exact .inr ⟨mem_thirds.mpr ⟨hxl, y, mem_block.mpr ⟨ys, hyi⟩, z, mem_block.mpr ⟨zs, hzi⟩,
    ht⟩, hs, hxi⟩

private theorem mem_join {S : List Nat} {d : Nat → α} {i : α} {x : Nat}
    (hs : ∀ a ∈ S, Label a) (hx : x ∈ block S d i ++ extra S d i) :
    Label x ∧ d x = i := by
  rw [List.mem_append, mem_block, mem_extra] at hx
  rcases hx with ⟨h, he⟩ | ⟨h, _, he⟩
  · exact ⟨hs x h, he⟩
  · exact ⟨(mem_thirds.mp h).1, he⟩

private theorem extras_valid {S : List Nat} {d : Nat → α} (i : α)
    (hs : ∀ a ∈ S, Label a) (h : Covers d S) :
    validExtras (block S d i) (extra S d i) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply decide_eq_true
  intro hin
  obtain ⟨_, hxi⟩ := mem_join hs hin
  obtain ⟨hxl, y, hy, z, hz, ht⟩ := mem_thirds.mp hx
  obtain ⟨hy', hyS, hyi⟩ := mem_extra.mp hy
  obtain ⟨hz', hzS, hzi⟩ := mem_extra.mp hz
  exact (h y z x (mem_thirds.mp hy').1 (mem_thirds.mp hz').1 hxl (hyi.trans hzi.symm)
    (hzi.trans hxi.symm) (by unfold Tri at *; omega)).elim hyS hzS

private theorem exact_core {S : List Nat} {d : Nat → α} (i : α)
    (hs : ∀ a ∈ S, Label a) (h : Covers d S) (x : Nat) :
    x ∈ core (block S d i) (extra S d i) ↔ InCore d i x := by
  rw [core, List.mem_append, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro (hx | ⟨hx,hx'⟩)
    · obtain ⟨hx', _, hxi⟩ := mem_extra.mp hx
      obtain ⟨hxl, y, hy, z, hz, ht⟩ := mem_thirds.mp hx'
      obtain ⟨hys,hyi⟩ := mem_block.mp hy
      obtain ⟨hzs,hzi⟩ := mem_block.mp hz
      exact ⟨hxl, hxi, y, z, hs y hys, hs z hzs, hyi, hzi, ht⟩
    · obtain ⟨hxl, y, hy, z, hz, ht⟩ := mem_thirds.mp hx'
      obtain ⟨hyl,hyi⟩ := mem_join hs hy
      obtain ⟨hzl,hzi⟩ := mem_join hs hz
      exact ⟨hxl, (mem_block.mp hx).2, y, z, hyl, hzl, hyi, hzi, ht⟩
  · intro hx
    rcases List.mem_append.mp (core_mem_join h hx) with hxb | hxe
    · obtain ⟨hxl, hxi, y, z, hy, hz, hyi, hzi, ht⟩ := hx
      have hy' : InCore d i y := ⟨hy, hyi, z, x, hz, hxl, hzi, hxi, by unfold Tri at *; omega⟩
      have hz' : InCore d i z := ⟨hz, hzi, x, y, hxl, hy, hxi, hyi, by unfold Tri at *; omega⟩
      exact .inr ⟨hxb, mem_thirds.mpr
        ⟨hxl, y, core_mem_join h hy', z, core_mem_join h hz', ht⟩⟩
    · exact .inl hxe

/-- The enumeration contains the exact core of each colour. The theorem
also covers colours absent from the support and repeated triangle labels. -/
theorem candidates_complete {S : List Nat} {d : Nat → α} (i : α)
    (hs : ∀ a ∈ S, Label a) (h : Covers d S) :
    ∃ C ∈ candidates S (block S d i), ∀ x, x ∈ C ↔ InCore d i x :=
  ⟨_, List.mem_map.mpr ⟨extra S d i, List.mem_filter.mpr
    ⟨filter_mem_choices _ _, extras_valid i hs h⟩, rfl⟩, exact_core i hs h⟩

end ClassicalSchur.ThreeSplit
