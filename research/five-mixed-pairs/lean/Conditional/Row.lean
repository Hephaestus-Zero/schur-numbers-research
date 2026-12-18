/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.MaxClique

/-!
# From the local bit tests to a bound in the full group

The row spacing is 13 or 26. A colour is described by the unsigned
labels of its core. Every other reserved label belongs to a different
colour. The same set of free labels works for either member of a pair.
-/

namespace ClassicalSchur.Row
open ThreeSplit.Cycle

def rowSteps (g : Nat) :=
  (List.range' 1 545).filter (fun d => d % g == 0)

def free (g : Nat) (H : List Nat) :=
  (rowSteps g).filter fun d => decide (d ≤ 273) && !H.contains d

def Aligned (g : Nat) (F : List Nat) : Prop :=
  ∀ x ∈ F, 1 ≤ x ∧ x ≤ 273 ∧ x % g = 0

instance (g : Nat) (F : List Nat) : Decidable (Aligned g F) := by
  unfold Aligned
  infer_instance

def Respects (c : Colouring) (i : Colour) (F H : List Nat) :=
  ∀ x ∈ H, c x = i → x ∈ F

variable {c : Colouring} {i j : Colour} {F G H E T X : List Nat}
  {x y g n a b : Nat}

private theorem member : x ∈ rowSteps g ↔ pos x ∧ x % g = 0 := by
  simp only [rowSteps,List.mem_filter,List.mem_range',beq_iff_eq,pos]
  constructor
  · rintro ⟨⟨i,p,q⟩,e⟩
    exact ⟨⟨by omega,by omega⟩,e⟩
  · rintro ⟨⟨p,q⟩,e⟩
    exact ⟨⟨x-1,by omega,by omega⟩,e⟩

private theorem difference (hg : g = 13 ∨ g = 26) (hx : x < 546) (hy : y < 546) :
    gap x y % g = 0 ↔ x%g = y%g := by
  rcases hg with rfl|rfl <;> unfold gap <;> omega

theorem in_row (hg : g = 13 ∨ g = 26) (al : Aligned g F)
    (k : Core c i (signed F)) {d e : Nat} (h : Link c i d e) : d % g = 0 := by
  have mem := k.first _ _ h
  rcases List.mem_append.mp mem with m|m
  · exact (al d m).2.2
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  obtain ⟨lo,hi,eq⟩ := al x hx
  rcases hg with rfl|rfl <;> unfold opposite <;> omega

theorem extension (hg : g = 13 ∨ g = 26) (al : Aligned g F) (sub : F ⊆ H)
    (res : Respects c i F H) (sym : Symmetric c) (k : Core c i (signed F))
    (cert : complete E (mask (signed F)) (free g H) = true) :
    ∃ m ∈ E, ∀ d ∈ rowSteps g, c d = i → m.testBit d = true := by
  have good : ∀ d ∈ free g H, pos d ∧ d ∉ signed F := by
    intro d hd
    have hd : (pos d ∧ d % g = 0) ∧ d ≤ 273 ∧ d ∉ H := by
      simpa [free,member] using hd
    refine ⟨hd.1.1,?_⟩
    intro bad
    rcases List.mem_append.mp bad with h|h
    · exact hd.2.2 (sub h)
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    have hi := (al x hx).2.1
    unfold opposite at eq
    exact hd.2.2 (by rw [show d = x by omega]; exact sub hx)
  obtain ⟨m,hm,base,steps⟩ := complete_sound k sym k.painted good cert
  refine ⟨m,hm,?_⟩
  have low (d : Nat) (he : d ∈ rowSteps g) (h : d ≤ 273) (col : c d = i) :
      m.testBit d = true ∧ m.testBit (opposite d) = true := by
    by_cases used : d ∈ H
    · have u := res d used col
      exact ⟨base _ (bit_mask.mpr (List.mem_append.mpr (.inl u))),
        base _ (bit_mask.mpr (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨d,u,rfl⟩))))⟩
    exact steps _ (by simp [free,he,h,used]) col
  intro d hd col
  by_cases u : d ≤ 273
  · exact (low _ hd u col).1
  obtain ⟨pd,div⟩ := member.mp hd
  have ho : opposite d ∈ rowSteps g := by
    apply member.mpr
    refine ⟨pd.opp,?_⟩
    rcases hg with rfl|rfl <;> unfold pos opposite at * <;> omega
  have le : opposite d ≤ 273 := by unfold opposite; omega
  have e := (low _ ho le ((sym _ pd).trans col)).2
  rwa [opp_opp pd] at e


private theorem same_row (hg : g = 13 ∨ g = 26)
    (aF : Aligned g F) (aG : Aligned g G)
    (k : Core c i (signed F)) (l : Core c j (signed G))
    (cl : Clique c [i,j] X) (sym : Symmetric c)
    (u : Nat) (hu : u ∈ X) (v : Nat) (hv : v ∈ X) (w : Nat) (hw : w ∈ X)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (e : c (gap u v) = c (gap u w)) (f : c (gap u v) = c (gap v w)) :
    u % g = v % g ∧ u % g = w % g := by
  have pu := cl.small u hu
  have pv := cl.small v hv
  have pw := cl.small w hw
  have dv := gap_pos pu pv uv
  have dw := gap_pos pu pw uw
  have ne : gap u v ≠ gap u w := by
    intro h
    have z := congrArg (shift u) h
    rw [shift_gap pu pv,shift_gap pu pw] at z
    exact vw z
  have apply_one {i F} (al : Aligned g F) (s : Core c i (signed F))
      (c1 : c (gap u v) = i) :
      u % g = v % g ∧ u % g = w % g := by
    have c2 := e.symm.trans c1
    have c3 := f.symm.trans c1
    have c4 := (reverse_edge sym pv pw vw).trans c3
    constructor
    · apply (difference hg pu pv).mp
      exact in_row hg al s ⟨dv,dw,ne,c1,c2,by rwa [gap_gap pu pv pw]⟩
    · apply (difference hg pu pw).mp
      exact in_row hg al s ⟨dw,dv,Ne.symm ne,c2,c1,by rwa [gap_gap pu pw pv]⟩
  rcases List.mem_cons.mp (cl.edge u hu v hv uv) with h|h
  · exact apply_one aF k h
  · exact apply_one aG l (List.mem_singleton.mp h)

/-- All computational input for a two-colour row bound. The list H
may omit some reserved labels. Each family may include arbitrarily
large supersets of the actual steps. -/
structure Test (g : Nat) (F G H E T : List Nat) (n : Nat) : Prop where
  spacing : g = 13 ∨ g = 26
  left : Aligned g F
  right : Aligned g G
  useF : ∀ x ∈ F, x ∈ H
  useG : ∀ x ∈ G, x ∈ H
  familyF : complete E (mask (signed F)) (free g H) = true
  familyG : complete T (mask (signed G)) (free g H) = true
  bound : unionBound (rowSteps g) E T n = true

theorem Test.sound (test : Test g F G H E T n)
    (sym : Symmetric c) (k : Core c i (signed F)) (l : Core c j (signed G))
    (fi : Respects c i F H) (gj : Respects c j G H)
    (ma : Bound c [i] a) (mb : Bound c [j] b) (mina : 2 ≤ a) (minb : 2 ≤ b)
    (ba : 2*a ≤ n) (bb : 2*b ≤ n) (sum : 1+a+b ≤ n) :
    Bound c [i,j] n := by
  intro X cl
  have hg := test.spacing
  by_cases row : ∀ u ∈ X, ∀ v ∈ X, u % g = v % g
  · obtain ⟨x,hx,ux⟩ := extension hg test.left test.useF fi sym k test.familyF
    obtain ⟨y,hy,uy⟩ := extension hg test.right test.useG gj sym l test.familyG
    have ok := List.all_eq_true.mp (List.all_eq_true.mp test.bound x hx) y hy
    have step (u : Nat) (hu : u ∈ X) (v : Nat) (hv : v ∈ X) (ne : u ≠ v) :
        gap u v ∈ rowSteps g :=
      member.mpr ⟨gap_pos (cl.small _ hu) (cl.small _ hv) ne,
        (difference hg (cl.small _ hu) (cl.small _ hv)).mpr (row _ hu _ hv)⟩
    apply localBound_sound cl.small cl.nd _ step (by omega) ok
    intro u hu v hv ne
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp (cl.edge u hu v hv ne) with c1|c2
    · exact .inl (ux _ (step _ hu _ hv ne) c1)
    · exact .inr (uy _ (step _ hu _ hv ne) (List.mem_singleton.mp c2))
  have differ : ∃ u ∈ X, ∃ v ∈ X, u % g ≠ v % g := by
    apply Classical.byContradiction
    intro h
    apply row
    intro u hu v hv
    exact Classical.byContradiction fun d => h ⟨_,hu,_,hv,d⟩
  obtain ⟨u,hu,v,hv,d⟩ := differ
  apply across_bound cl sym ma mb mina minb ba bb sum (fun p => decide (u%g = p%g)) _
    ⟨_,hu,by simp⟩ ⟨_,hv,by simp [d]⟩
  intro s hs t ht w hw st sw tw e f
  obtain ⟨r1,r2⟩ := same_row hg test.left test.right k l cl sym s hs t ht w hw st sw tw e f
  simp [← r1,← r2]

end ClassicalSchur.Row


namespace ClassicalSchur.Row
open ThreeSplit.Cycle

/-- Public form of a verified two-colour bound. -/
def PairLimit (F G H : List Nat) (n : Nat) : Prop :=
  ∀ {c : Colouring} {i j : Colour} {a b : Nat}, Symmetric c →
    Core c i (signed F) → Core c j (signed G) →
    Respects c i F H → Respects c j G H →
    Bound c [i] a → Bound c [j] b → 2 ≤ a → 2 ≤ b →
    2*a ≤ n → 2*b ≤ n → 1+a+b ≤ n → Bound c [i,j] n

theorem of_test {g n : Nat} {F G H E T : List Nat} (t : Test g F G H E T n) :
    PairLimit F G H n :=
  fun sym k l fi gj ma mb mina minb ba bb sum =>
    t.sound sym k l fi gj ma mb mina minb ba bb sum

end ClassicalSchur.Row
