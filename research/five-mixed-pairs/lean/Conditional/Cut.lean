/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitFrame

/-!
# Two-colour cliques across a cut

If no monochromatic triangle crosses a nontrivial cut, the size of a
two-colour clique is bounded by the two single-colour bounds. The proof
uses no information about vertices on the same side of the cut.
-/

namespace ClassicalSchur.Row

open ThreeSplit.Cycle

variable {c : Colouring} {X Y Z : List Nat} {i j : Colour} {x y z : Nat}
  {a b n : Nat}

theorem reverse_edge (sym : Symmetric c) (hx : x < 546) (hy : y < 546)
    (ne : x ≠ y) : c (gap y x) = c (gap x y) := by
  have k : gap y x = opposite (gap x y) := by
    unfold gap opposite
    by_cases h : x < y <;> omega
  rw [k,sym _ (gap_pos hx hy ne)]

def Solid (c : Colouring) (i : Colour) (X : List Nat) :=
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v → c (gap u v) = i

def Triangle (c : Colouring) (i : Colour) (X : List Nat) :=
  ∃ u ∈ X, ∃ v ∈ X, ∃ w ∈ X, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
    c (gap u v) = i ∧ c (gap u w) = i ∧ c (gap v w) = i

theorem solid_bound {K : List Colour} (cl : Clique c K X)
    (nd : Y.Nodup) (sub : Y ⊆ X) (sol : Solid c i Y) (m : Bound c [i] a) :
    Y.length ≤ a :=
  m Y ⟨nd,fun _ hx => cl.small _ (sub hx),
    fun _ hx _ hy ne => List.mem_singleton.mpr (sol _ hx _ hy ne)⟩

theorem triangle_of_three (nd : Y.Nodup) (sol : Solid c i Y)
    (h : 3 ≤ Y.length) : Triangle c i Y := by
  match Y with
  | [] | [_] | [_,_] => simp at h
  | x::y::z::zs =>
    have hx : x ∈ x::y::z::zs := by simp
    have hy : y ∈ x::y::z::zs := by simp
    have hz : z ∈ x::y::z::zs := by simp
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have xy : x ≠ y := nd.1.1
    have xz : x ≠ z := nd.1.2.1
    have yz : y ≠ z := nd.2.1.1
    exact ⟨_,hx,_,hy,_,hz,xy,xz,yz,sol _ hx _ hy xy,sol _ hx _ hz xz,sol _ hy _ hz yz⟩

theorem triangle_up (sub : Y ⊆ X) (h : Triangle c i Y) : Triangle c i X := by
  obtain ⟨u,hu,v,hv,w,hw,t⟩ := h
  exact ⟨u,sub hu,v,sub hv,w,sub hw,t⟩

theorem exchange (cl : Clique c [i,j] X) : Clique c [j,i] X := by
  refine ⟨cl.nd,cl.small,?_⟩
  intro u hu v hv ne
  simpa [or_comm] using cl.edge u hu v hv ne

theorem other (cl : Clique c [i,j] X) (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (h : c (gap x y) ≠ i) : c (gap x y) = j :=
  List.mem_singleton.mp ((List.mem_cons.mp (cl.edge _ hx _ hy ne)).resolve_left h)

private theorem at_most_two (cl : Clique c [i,j] X) (hx : x ∈ X)
    (ni : ¬Triangle c i X) (nj : ¬Triangle c j X) : (nbr c X x i).length ≤ 2 := by
  have sm : nbr c X x i ⊆ X := fun {_} h => ((mem_nbr cl.nd).mp h).1
  have sol : Solid c j (nbr c X x i) := by
    intro u hu v hv ne
    obtain ⟨hu,xu,eu⟩ := (mem_nbr cl.nd).mp hu
    obtain ⟨hv,xv,ev⟩ := (mem_nbr cl.nd).mp hv
    exact other cl hu hv ne fun e => ni ⟨x,hx,u,hu,v,hv,xu,xv,ne,eu,ev,e⟩
  apply Classical.byContradiction
  intro h
  exact nj (triangle_up sm (triangle_of_three (nbr_nd cl.nd) sol (by omega)))

theorem triangle_of_six (cl : Clique c [i,j] X) (h : 6 ≤ X.length) :
    Triangle c i X ∨ Triangle c j X := by
  by_cases hi : Triangle c i X
  · exact .inl hi
  by_cases hj : Triangle c j X
  · exact .inr hj
  have hn : X ≠ [] := by rintro rfl; simp at h
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
  have sum := count_cover [i,j] (X.erase x) (fun k v => decide (c (gap x v) = k))
    (fun _ => 2) (by
      intro v hv
      have ne : x ≠ v := fun e => cl.nd.not_mem_erase (a := x) (e ▸ hv)
      exact ⟨_,cl.edge x hx _ (List.mem_of_mem_erase hv) ne,decide_eq_true rfl⟩) (by
      intro k hk
      simp at hk
      rcases hk with rfl|rfl
      · exact at_most_two cl hx hi hj
      · exact at_most_two (exchange cl) hx hj hi)
  have bound := sum.1
  rw [List.length_erase_of_mem hx] at bound
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at bound
  omega

/-- An apex on one side and a base on the other cannot form a
monochromatic triangle. -/
def Across (c : Colouring) (Y Z : List Nat) :=
  ∀ u ∈ Y, ∀ v ∈ Z, ∀ w ∈ Z, v ≠ w → c (gap u v) = c (gap u w) →
    c (gap u v) ≠ c (gap v w)


/-- Any two bases opposite a monochromatic triangle have a common
neighbour in the other colour. -/
theorem solid_across (cl : Clique c [i,j] X) (sym : Symmetric c)
    (sub : Y ⊆ X) (oth : Z ⊆ X) (sep : ∀ u ∈ Y, ∀ v ∈ Z, u ≠ v)
    (yz : Across c Y Z) (zy : Across c Z Y)
    (t : Triangle c i Y) : Solid c i Z := by
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,e,f,g⟩ := t
  have majority (p : Nat) (hp : p ∈ Z) :
      (c (gap u p) = j ∧ c (gap v p) = j) ∨
      (c (gap u p) = j ∧ c (gap w p) = j) ∨
      (c (gap v p) = j ∧ c (gap w p) = j) := by
    have both (r : Nat) (hr : r ∈ Y) (s : Nat) (hs : s ∈ Y) (ne : r ≠ s)
        (k : c (gap r s) = i) : c (gap r p) = j ∨ c (gap s p) = j := by
      by_cases z : c (gap r p) = i
      · right
        apply other cl (sub hs) (oth hp) (sep _ hs _ hp)
        intro bad
        have ep := (reverse_edge sym (cl.small _ (sub hr)) (cl.small _ (oth hp))
          (sep _ hr _ hp)).trans z
        have sp := (reverse_edge sym (cl.small _ (sub hs)) (cl.small _ (oth hp))
          (sep _ hs _ hp)).trans bad
        exact zy p hp r hr s hs ne (ep.trans sp.symm) (ep.trans k.symm)
      exact .inl (other cl (sub hr) (oth hp) (sep _ hr _ hp) z)
    have := both u hu v hv uv e
    have := both u hu w hw uw f
    have := both v hv w hw vw g
    grind
  intro p hp q hq ne
  have e1 := majority p hp
  have e2 := majority q hq
  have common : ∃ r ∈ Y, c (gap r p) = j ∧ c (gap r q) = j := by
    rcases e1 with h|h|h <;> rcases e2 with k|k|k
    · exact ⟨u,hu,h.1,k.1⟩
    · exact ⟨u,hu,h.1,k.1⟩
    · exact ⟨v,hv,h.2,k.1⟩
    · exact ⟨u,hu,h.1,k.1⟩
    · exact ⟨u,hu,h.1,k.1⟩
    · exact ⟨w,hw,h.2,k.2⟩
    · exact ⟨v,hv,h.1,k.2⟩
    · exact ⟨w,hw,h.2,k.2⟩
    · exact ⟨v,hv,h.1,k.1⟩
  obtain ⟨r,hr,c1,c2⟩ := common
  exact other (exchange cl) (oth hp) (oth hq) ne fun bad =>
    yz r hr p hp q hq ne (c1.trans c2.symm) (c1.trans bad.symm)

private theorem two_small (cl : Clique c [i,j] X) (sym : Symmetric c)
    (sub : Y ⊆ X) (oth : Z ⊆ X) (sep : ∀ u ∈ Y, ∀ v ∈ Z, u ≠ v)
    (yz : Across c Y Z) (zy : Across c Z Y)
    (sol : Solid c i Z) {p q : Nat} (hp : p ∈ Z) (hq : q ∈ Z) (pq : p ≠ q)
    (nd : Y.Nodup) :
    (Y.filter (fun v => decide (c (gap p v) = i))).length ≤ 1 := by
  let S := Y.filter (fun v => decide (c (gap p v) = i))
  have eq (x : Nat) (hx : x ∈ S) : x ∈ Y ∧ c (gap p x) = i := by
    simpa [S] using hx
  have opp (x : Nat) (hx : x ∈ S) : c (gap q x) = j := by
    have ym := (eq x hx).1
    have rev (r : Nat) (hr : r ∈ Z) : c (gap r x) = c (gap x r) :=
      reverse_edge sym (cl.small _ (sub ym)) (cl.small _ (oth hr)) (sep _ ym _ hr)
    apply other cl (oth hq) (sub ym) (sep _ ym _ hq).symm
    intro k
    have a := (rev _ hp).symm.trans (eq x hx).2
    have b := (rev _ hq).symm.trans k
    exact yz _ ym _ hp _ hq pq (a.trans b.symm) (a.trans (sol _ hp _ hq pq).symm)
  have one : ∀ x ∈ S, ∀ y ∈ S, x = y := by
    intro x hx y hy
    obtain ⟨u,e⟩ := eq x hx
    obtain ⟨v,f⟩ := eq y hy
    by_cases ne : x = y
    · exact ne
    have blue := other cl (sub u) (sub v) ne fun bad =>
      zy _ hp x u y v ne (e.trans f.symm) (e.trans bad.symm)
    exact False.elim (zy _ hq x u y v ne ((opp x hx).trans (opp y hy).symm)
      ((opp x hx).trans blue.symm))
  have nod : S.Nodup := nd.filter _
  change S.length ≤ 1
  match S with
  | [] | [_] => simp
  | u::v::vs =>
    have k := one u (by simp) v (by simp)
    simp [k] at nod


private theorem triangle_side (cl : Clique c [i,j] X) (sym : Symmetric c)
    (sub : Y ⊆ X) (oth : Z ⊆ X) (sep : ∀ u ∈ Y, ∀ v ∈ Z, u ≠ v)
    (yz : Across c Y Z) (zy : Across c Z Y) (nd : Y.Nodup) (nd' : Z.Nodup)
    (nz : Z ≠ []) (t : Triangle c i Y)
    (ma : Bound c [i] a) (mb : Bound c [j] b) (minb : 2 ≤ b)
    (ba : 2*a ≤ n) (sum : 1+a+b ≤ n) : Y.length + Z.length ≤ n := by
  have sol := solid_across cl sym sub oth sep yz zy t
  by_cases many : 3 ≤ Z.length
  · have tri := triangle_of_three nd' sol many
    have r := solid_across cl sym oth sub (fun v hv u hu => (sep _ hu _ hv).symm) zy yz tri
    have h1 := solid_bound cl nd sub r ma
    have h2 := solid_bound cl nd' oth sol ma
    omega
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ nz
  let isRed := fun v => decide (c (gap p v) = i)
  let R := Y.filter isRed
  let B := Y.filter fun v => !(isRed v)
  have r (v : Nat) (hv : v ∈ R) : v ∈ Y ∧ c (gap p v) = i := by
    simpa [R,isRed] using hv
  have blue (v : Nat) (hv : v ∈ B) : v ∈ Y ∧ c (gap p v) = j := by
    have k : v ∈ Y ∧ c (gap p v) ≠ i := by simpa [B,isRed] using hv
    exact ⟨k.1,other cl (oth hp) (sub k.1) (sep _ k.1 _ hp).symm k.2⟩
  have sb : Solid c i B := by
    intro u hu v hv ne
    obtain ⟨a,e⟩ := blue u hu
    obtain ⟨d,f⟩ := blue v hv
    exact other (exchange cl) (sub a) (sub d) ne fun bad =>
      zy _ hp _ a _ d ne (e.trans f.symm) (e.trans bad.symm)
  have bl : B.length ≤ a :=
    solid_bound cl (nd.filter _) (fun {_} h => sub (List.mem_filter.mp h).1) sb ma
  have len : Y.length = R.length+B.length := splitLength Y isRed
  by_cases two : 2 ≤ Z.length
  · have hz : Z.erase p ≠ [] := by
      have e := List.length_erase_of_mem hp
      intro k
      rw [k,List.length_nil] at e
      omega
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hz
    have pq : p ≠ q := fun he => nd'.not_mem_erase (a:=p) (he ▸ hq)
    have rl : R.length ≤ 1 :=
      two_small cl sym sub oth sep yz zy sol hp (List.mem_of_mem_erase hq) pq nd
    omega
  have sr : Solid c j R := by
    intro u hu v hv ne
    obtain ⟨a,e⟩ := r u hu
    obtain ⟨d,f⟩ := r v hv
    exact other cl (sub a) (sub d) ne fun bad =>
      zy _ hp _ a _ d ne (e.trans f.symm) (e.trans bad.symm)
  have rl : R.length ≤ b :=
    solid_bound cl (nd.filter _) (fun {_} h => sub (List.mem_filter.mp h).1) sr mb
  omega

/-- A two-colour clique crossing two or more rows is small. -/
theorem across_bound (cl : Clique c [i,j] X) (sym : Symmetric c)
    (ma : Bound c [i] a) (mb : Bound c [j] b) (mina : 2 ≤ a) (minb : 2 ≤ b)
    (ba : 2*a ≤ n) (bb : 2*b ≤ n) (sum : 1+a+b ≤ n)
    (row : Nat → Bool) (cross : ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X,
      u ≠ v → u ≠ w → v ≠ w → c (gap u v) = c (gap u w) →
      c (gap u v) = c (gap v w) → row u = row v ∧ row u = row w)
    (yes : ∃ v ∈ X, row v = true) (no : ∃ v ∈ X, row v = false) : X.length ≤ n := by
  by_cases sm : X.length ≤ 5
  · omega
  have side {i j : Colour} {a b : Nat} (cl : Clique c [i,j] X)
      (ma : Bound c [i] a) (mb : Bound c [j] b) (minb : 2 ≤ b)
      (ba : 2*a ≤ n) (sum : 1+a+b ≤ n) (t : Triangle c i X) : X.length ≤ n := by
    obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw,e,f,g⟩ := t
    obtain ⟨rv,rw⟩ := cross _ hu _ hv _ hw uv uw vw (e.trans f.symm) (e.trans g.symm)
    let p := fun x => decide (row x = row u)
    let Y := X.filter p
    let Z := X.filter fun x => !(p x)
    have mY (x : Nat) : x ∈ Y ↔ x ∈ X ∧ row x = row u := by simp [Y,p]
    have mZ (x : Nat) : x ∈ Z ↔ x ∈ X ∧ row x ≠ row u := by simp [Z,p]
    have dis : ∀ x ∈ Y, ∀ y ∈ Z, x ≠ y := by
      rintro x hx y hy rfl
      exact ((mZ x).mp hy).2 ((mY x).mp hx).2
    have yz : Across c Y Z := by
      intro x hx y hy z hz ne e1 e2
      have k := cross _ ((mY x).mp hx).1 _ ((mZ y).mp hy).1 _ ((mZ z).mp hz).1
        (dis _ hx _ hy) (dis _ hx _ hz) ne e1 e2
      exact ((mZ y).mp hy).2 (k.1.symm.trans ((mY x).mp hx).2)
    have zy : Across c Z Y := by
      intro x hx y hy z hz ne e1 e2
      have k := cross _ ((mZ x).mp hx).1 _ ((mY y).mp hy).1 _ ((mY z).mp hz).1
        (dis _ hy _ hx).symm (dis _ hz _ hx).symm ne e1 e2
      exact ((mZ x).mp hx).2 (k.1.trans ((mY y).mp hy).2)
    have nz : Z ≠ [] := by
      obtain ⟨y,hy,ey⟩ := yes
      obtain ⟨z,hz,ez⟩ := no
      intro empty
      have h1 : y ∉ Z := by simp [empty]
      have h2 : z ∉ Z := by simp [empty]
      rw [mZ] at h1 h2
      grind
    have tri : Triangle c i Y :=
      ⟨u,(mY _).mpr ⟨hu,rfl⟩,v,(mY _).mpr ⟨hv,rv.symm⟩,w,(mY _).mpr ⟨hw,rw.symm⟩,
        uv,uw,vw,e,f,g⟩
    rw [splitLength X p]
    exact triangle_side cl sym (fun {_} h => (List.mem_filter.mp h).1)
      (fun {_} h => (List.mem_filter.mp h).1)
      dis yz zy (cl.nd.filter _) (cl.nd.filter _) nz tri ma mb minb ba sum
  rcases triangle_of_six cl (by omega) with t|t
  · exact side cl ma mb minb ba sum t
  · exact side (exchange cl) mb ma mina bb (by omega) t

end ClassicalSchur.Row
