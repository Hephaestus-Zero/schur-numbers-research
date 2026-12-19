/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitUnits

/-!
# Excluding the balanced eleven-point configuration

For each known vertex we have two lists of three possible neighbours.
Exactly one point of each list must be absent. Choose a list not yet
satisfying this rule and branch only on the missing point. A closed proper
component has to leave room for a vertex and four neighbours outside it.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

structure Triple (P : List Nat) : Prop where
  size : P.length = 3
  valid : ∀ d ∈ signed P, pos d
  distinct : (signed P).Nodup

namespace Walk

variable {P D X Y R : List Nat} {x y : Nat}

def rows (P Y : List Nat) : List (List Nat) :=
  Y.flatMap fun x => [P.map (shift x), (P.map opposite).map (shift x)]

def holes (X R : List Nat) := R.filter fun v => !X.contains v

def regular (P X : List Nat) : Prop := ∀ R ∈ rows P X, (holes X R).length = 1

def search (P : List Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | fuel+1, Y =>
    if Y.contains 182 || 11 < Y.length then true
    else
      match (rows P Y).find? (fun R => (holes Y R).length != 1) with
      | none => decide (7 ≤ Y.length ∧ Y.length ≤ 10)
      | some R =>
        let absent := holes Y R
        absent.all fun d => search P fuel (absent.erase d ++ Y)

private theorem mem_rows : R ∈ rows P X ↔
    ∃ x ∈ X, ∃ D ∈ [P, P.map opposite], R = D.map (shift x) := by
  simp [rows]

private theorem mem_holes : x ∈ holes X R ↔ x ∈ R ∧ x ∉ X := by
  simp [holes]

private theorem row_nd (hp : Triple P) (hr : R ∈ rows P X) : R.Nodup := by
  obtain ⟨x,_,D,hd,rfl⟩ := mem_rows.mp hr
  apply mapND
  · have := List.nodup_append.mp hp.distinct
    simp at hd
    rcases hd with rfl | rfl
    · exact this.1
    · exact this.2.1
  intro a ha b hb he
  have sub : D ⊆ signed P := by
    intro d h
    simp at hd
    rcases hd with rfl | rfl <;> simp [signed,h]
  have := (hp.valid _ (sub ha)).2
  have := (hp.valid _ (sub hb)).2
  unfold shift at he
  omega

theorem regular_of_balanced (hp : Triple P) (nd : X.Nodup)
    (small : ∀ v ∈ X, v < 546) (bal : Balanced P X) : regular P X := by
  intro R hr
  have nr := row_nd hp hr
  obtain ⟨x,hx,D,hd,rfl⟩ := mem_rows.mp hr
  have eq : ((D.map (shift x)).filter X.contains).Perm
      (X.filter fun y => decide (gap x y ∈ D)) := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup nr)
      (List.filter_sublist.nodup nd)).mpr
    intro z
    simp only [List.mem_filter,List.mem_map,List.contains_iff_mem,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hz⟩
      have h : a ∈ signed P := by
        simp at hd
        rcases hd with rfl | rfl <;> simp [signed,ha]
      exact ⟨hz,by rwa [gap_shift (small _ hx) (hp.valid _ h).2]⟩
    · rintro ⟨hz,hm⟩
      exact ⟨⟨_,hm,shift_gap (small _ hx) (small _ hz)⟩,hz⟩
  have size : D.length = 3 := by
    simp at hd
    rcases hd with rfl | rfl <;> simp [hp.size]
  have h := splitLength (D.map (shift x)) X.contains
  rw [eq.length_eq,bal _ hx _ hd,List.length_map,size] at h
  unfold holes
  omega

/-- If a subset already satisfies every row, it cannot have a neighbour
in the remainder of the eleven-point set. -/
private theorem closed (sub : Y ⊆ X) (rx : regular P X) (ry : regular P Y)
    (hr : R ∈ rows P Y) (hx : x ∈ X) (hm : x ∈ R) : x ∈ Y := by
  have he : R ∈ rows P X := by
    obtain ⟨z,hz,w⟩ := mem_rows.mp hr
    exact mem_rows.mpr ⟨z,sub hz,w⟩
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp (rx _ he)
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp (ry _ hr)
  have man := mem_holes.mp (show a ∈ holes X R by simp [ha])
  have mab : a ∈ holes Y R := mem_holes.mpr ⟨man.1,fun e => man.2 (sub e)⟩
  rw [hb,List.mem_singleton] at mab
  subst b
  by_cases h : x ∈ Y
  · exact h
  have he := mem_holes.mpr ⟨hm,h⟩
  rw [hb,List.mem_singleton] at he
  exact False.elim (man.2 (he ▸ hx))

private theorem no_small_remainder (hp : Triple P) (sm : ∀ v ∈ X, v < 546)
    (len : X.length = 11) (rx : regular P X) (nd : Y.Nodup) (sub : Y ⊆ X)
    (ry : regular P Y) (lo : 7 ≤ Y.length) (hi : Y.length ≤ 10)
    (nx : X.Nodup) : False := by
  have outside : ∃ x ∈ X, x ∉ Y := by
    apply Classical.byContradiction
    intro hn
    have ss : X ⊆ Y := by
      intro a ha
      exact Classical.byContradiction fun h => hn ⟨a,ha,h⟩
    have := nx.length_le_of_subset ss
    omega
  obtain ⟨x,hx,nxy⟩ := outside
  let Z := ((signed P).map (shift x)).filter X.contains
  have inZ {z : Nat} (hz : z ∈ Z) :
      z ∈ X ∧ ∃ d ∈ signed P, shift x d = z := by
    simpa [Z,and_comm] using hz
  have two (D : List Nat) (hd : D ∈ [P,P.map opposite]) :
      ((D.map (shift x)).filter X.contains).length = 2 := by
    have h := rx _ (mem_rows.mpr ⟨x,hx,D,hd,rfl⟩)
    have hs : D.length = 3 := by
      simp at hd
      rcases hd with rfl | rfl <;> simp [hp.size]
    have hl := splitLength (D.map (shift x)) X.contains
    rw [List.length_map,hs] at hl
    unfold holes at h
    omega
  have four : Z.length = 4 := by
    unfold Z signed
    rw [List.map_append,List.filter_append,List.length_append,two P (by simp),
      two (P.map opposite) (by simp)]
  have dn : (x :: Z).Nodup := by
    rw [List.nodup_cons]
    constructor
    · intro h
      obtain ⟨_,d,hd,he⟩ := inZ h
      have := hp.valid _ hd
      have := sm _ hx
      unfold pos shift at *
      omega
    · apply List.filter_sublist.nodup
      apply mapND hp.distinct
      intro a ha b hb he
      have := (hp.valid _ ha).2
      have := (hp.valid _ hb).2
      unfold shift at he
      omega
  have disj (z : Nat) (hz : z ∈ Z) : z ∉ Y := by
    intro hy
    obtain ⟨_,d,hd,rfl⟩ := inZ hz
    have back : shift (shift x d) (opposite d) = x := by
      obtain ⟨_,_⟩ := hp.valid _ hd
      have := sm _ hx
      unfold shift opposite
      omega
    have rev : opposite d ∈ signed P := by
      rcases List.mem_append.mp hd with h | h
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨d,h,rfl⟩))
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have := (hp.valid v (List.mem_append.mpr (.inl hv))).2
      exact List.mem_append.mpr (.inl (by rwa [show opposite (opposite v) = v by
        unfold opposite; omega]))
    have join (D : List Nat) (hd : D ∈ [P,P.map opposite]) (hm : opposite d ∈ D) : False :=
      nxy (closed sub rx ry (mem_rows.mpr ⟨_,hy,D,hd,rfl⟩) hx
        (List.mem_map.mpr ⟨_,hm,back⟩))
    exact (List.mem_append.mp rev).elim (join _ (by simp)) (join _ (by simp))
  have d : ((x :: Z) ++ Y).Nodup := by
    refine List.nodup_append.mpr ⟨dn,nd,?_⟩
    intro v hv w hw e
    subst w
    rcases List.mem_cons.mp hv with rfl | h
    · exact nxy hw
    · exact disj _ h hw
  have h := d.length_le_of_subset (show (x :: Z) ++ Y ⊆ X by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact hx
      · exact (inZ h).1
    · exact sub h)
  rw [List.length_append,List.length_cons,four] at h
  omega


theorem sound (hp : Triple P) (nx : X.Nodup) (sm : ∀ v ∈ X, v < 546)
    (len : X.length = 11) (rx : regular P X) (miss : 182 ∉ X)
    {fuel : Nat} (nd : Y.Nodup) (sub : Y ⊆ X) (done : search P fuel Y = true) : False := by
  induction fuel generalizing Y with
  | zero => simp [search] at done
  | succ fuel ih =>
    have no : 182 ∉ Y := fun h => miss (sub h)
    have sy := nd.length_le_of_subset sub
    rw [search, ite_eq_right (by simp [no]; omega)] at done
    split at done
    · rename_i hnone
      have ry : regular P Y := by
        intro R hr
        simpa using List.find?_eq_none.mp hnone R hr
      have lohi := of_decide_eq_true done
      exact no_small_remainder hp sm len rx nd sub ry lohi.1 lohi.2 nx
    · rename_i R hsome
      have hr := List.mem_of_find?_eq_some hsome
      have hx : R ∈ rows P X := by
        obtain ⟨z,hz,t⟩ := mem_rows.mp hr
        exact mem_rows.mpr ⟨z,sub hz,t⟩
      obtain ⟨d,hd⟩ := List.length_eq_one_iff.mp (rx _ hx)
      have hm := mem_holes.mp (show d ∈ holes X R by simp [hd])
      have hd' : d ∈ holes Y R := mem_holes.mpr ⟨hm.1,fun h => hm.2 (sub h)⟩
      apply ih _ _ (List.all_eq_true.mp done d hd')
      · have dr : (holes Y R).Nodup := List.filter_sublist.nodup (row_nd hp hr)
        refine List.nodup_append.mpr ⟨dr.erase _,nd,?_⟩
        intro a ha b hb e
        exact (mem_holes.mp (List.mem_of_mem_erase ha)).2 (e ▸ hb)
      · intro a ha
        rcases List.mem_append.mp ha with m | m
        · have hn : a ≠ d := by
            intro e
            have dr : (holes Y R).Nodup := List.filter_sublist.nodup (row_nd hp hr)
            exact dr.not_mem_erase (a := d) (e ▸ m)
          have mr := (mem_holes.mp (List.mem_of_mem_erase m)).1
          by_cases me : a ∈ X
          · exact me
          have he := mem_holes.mpr ⟨mr,me⟩
          rw [hd,List.mem_singleton] at he
          exact False.elim (hn he)
        · exact sub m

end Walk

/-- Translate the origin to a point whose forward 182-step is missing. -/
theorem no_balance (hp : Triple P) (checked : Walk.search P 12 [0] = true)
    (nd : X.Nodup) (sm : ∀ x ∈ X, x < 546) (len : X.length = 11) (bal : Balanced P X) :
    False := by
  have exists_gap : ∃ v ∈ X, shift v 182 ∉ X := by
    apply Classical.byContradiction
    intro h
    have z := card_step (d := 182) nd sm (fun v hv =>
      Classical.byContradiction fun e => h ⟨v,hv,e⟩)
    rw [len] at z
    contradiction
  obtain ⟨v,hv,miss⟩ := exists_gap
  let Y := X.map (gap v)
  have hv' := sm _ hv
  have ny : Y.Nodup := mapND nd _ (fun a ha b hb e => by
    rw [← shift_gap hv' (sm _ ha),e,shift_gap hv' (sm _ hb)])
  have sy : ∀ y ∈ Y, y < 546 := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    exact Nat.mod_lt _ (by decide)
  have by' : Balanced P Y := by
    intro h hh D hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    unfold Y
    rw [List.filter_map,List.length_map,← bal _ hx _ hd]
    congr 1
    apply List.filter_congr
    intro y hy
    simp [gap_gap hv' (sm _ hx) (sm _ hy)]
  apply Walk.sound hp ny sy (by simp [Y,len]) (Walk.regular_of_balanced hp ny sy by')
    _ (by simp) _ checked
  · intro h
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    exact miss (by rw [← e,shift_gap hv' (sm _ hx)]; exact hx)
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact List.mem_map.mpr ⟨v,hv,by unfold gap; omega⟩

end ClassicalSchur.ThreeSplit.Cycle
