/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.ThirdCentral
import Coupled.Place

/-!
# A selected colour on three or more mixed pairs has a nonbipartite link

The projection may select either endpoint as long as the terminal colour
is avoided. This freedom is useful when a label is switched to another colour.
-/

namespace ClassicalSchur.Coupled.Three
open ThreeSplit ThreeSplit.Cycle Growth ObstructionClosure546

variable {S L : List Nat} {f : Nat → Colour} {x y z t : Nat} {i : Colour}

private theorem covering (co : Covers f S) (allowed : ∀ d ∈ S, f d = i → d ∈ L) :
    Cover (circle f) i (L ++ L.map opposite) := by
  have mem (u : Nat) (p : pos u) (m : fold u ∈ S ∧ f (fold u) = i) :
      u ∈ L ++ L.map opposite := by
    have h := allowed _ m.1 m.2
    have e : u = fold u ∨ u = opposite (fold u) := by
      unfold fold MixedPairCore.rep opposite pos at *
      omega
    rw [List.mem_append]
    rcases e with a|a
    · exact .inl (a.symm ▸ h : u ∈ L)
    · exact .inr (List.mem_map.mpr ⟨_,h,a.symm⟩)
  exact fun u v l => (touches co l).imp (mem _ l.1) (mem _ l.2.1)

private theorem names (i j : Colour) :
    ∃ r : Colour → Colour, r i = 0 ∧ (i ≠ j → r j = 1) ∧ ∀ a b, r a = r b → a = b := by
  have all : ∀ a b : Colour, ∃ d e : Colour, a ≠ d ∧ a ≠ e ∧ d ≠ e ∧ (a ≠ b → d = b) := by
    decide +kernel
  obtain ⟨d,e,p,q,v,u⟩ := all i j
  obtain ⟨a,b,_,inj⟩ := good i d e p q v
  exact ⟨_,a,fun ne => by rwa [← u ne],inj⟩

private theorem only (co : Covers f S) (sub : S ⊆ [x,y,z,t]) (a : f x = 0)
    (b : f y = 0) (d : f z = 0) (e : f t = 0) (p : TwoParts (circle f) 0 []) : False := by
  have cover := covering (i := 0) co (fun j m _ => sub m)
  refine only_red (circle_sym f) p cover (Nat.le_refl 8) ?_
  intro j ne
  apply unused co
  intro u mu h
  have m := sub mu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> exact ne (h.symm.trans (by assumption))

private theorem simple_pin (co : Covers f S) (ht : 1 ≤ t ∧ t ≤ 272)
    (one : ∀ u ∈ S, f u = 1 → u = t) : Pin (circle f) 1 t := by
  have cover := covering (i := 1) (L := [t]) co (fun u m h =>
    List.mem_singleton.mpr (one u m h))
  exact ⟨ht.1,ht.2,cover⟩

private theorem named (co : Covers f S) (sub : S ⊆ [x,y,z,t]) (a : f x = 0)
    (b : f y = 0) (d : f z = 0) (e : f t = 1) (p : TwoParts (circle f) 0 [])
    (hx : Pick x) (hy : Pick y) (ht : 1 ≤ t ∧ t ≤ 272) (ne : x ≠ y)
    (q : z = 182 ∨ t = 182) : False := by
  have cases (u : Nat) (mu : u ∈ S) :
      ((u = x ∨ u = y ∨ u = z) ∧ f u = 0) ∨ (u = t ∧ f u = 1) := by
    have m := sub mu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> simp_all
  have one : Pin (circle f) 1 t := simple_pin co ht (fun u m h => by
    simpa [h] using cases u m)
  have clean (j : Colour) (h : j ≠ 0) (k : j ≠ 1) : Clean (circle f) j := by
    apply unused co
    intro u m eq
    rcases cases u m with g|g
    · exact h (eq.symm.trans g.2)
    · exact k (eq.symm.trans g.2)
  have cut : Cover (circle f) 0 (marks z x y) := by
    apply covering (L := [z,x,y]) co
    intro u m h
    have w := cases u m
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    grind
  by_cases centre : t = 182
  · subst t
    exact apart (circle_sym f) p cut (Nat.le_refl 6) one clean
  have eq := q.resolve_right centre
  subst z
  have eqx : fold x = x := by unfold Pick at hx; unfold fold MixedPairCore.rep; omega
  have eqy : fold y = y := by unfold Pick at hy; unfold fold MixedPairCore.rep; omega
  unfold Pick at hx hy
  exact central (circle_sym f) p cut (by unfold extra pos; omega)
    (by unfold extra pos; omega) (by rwa [circle,eqx]) (by rwa [circle,eqy])
    ne (by omega) one centre clean


theorem heavy (co : Covers f S) (sub : S ⊆ [x,y,z,t])
    (hx : Pick x) (hy : Pick y) (ht : 1 ≤ t ∧ t ≤ 272) (ne : x ≠ y)
    (q : z = 182 ∨ t = 182) (xy : f x = f y) (xz : f x = f z) :
    ¬ TwoParts (circle f) (f x) [] := by
  obtain ⟨r,first,second,inj⟩ := names (f x) (f t)
  let g := fun u => r (f u)
  have cv : Covers g S := by
    intro u v w a b d e h tr
    exact co _ _ _ a b d (inj _ _ e) (inj _ _ h) tr
  rintro ⟨side,cut⟩
  have p : TwoParts (circle g) 0 [] := by
    refine ⟨side,?_⟩
    rintro u v ⟨pu,pv,m,cu,cv,ce⟩
    exact cut _ _ ⟨pu,pv,m,inj _ _ (cu.trans first.symm),inj _ _ (cv.trans first.symm),
      inj _ _ (ce.trans first.symm)⟩
  have b : g y = 0 := (congrArg r xy.symm).trans first
  have d : g z = 0 := (congrArg r xz.symm).trans first
  by_cases xt : f x = f t
  · exact only cv sub first b d ((congrArg r xt.symm).trans first) p
  exact named cv sub first b d (second xt) p hx hy ht ne q

/-- The link of an actual nonterminal colour in the chosen projection. -/
def Bipartite (g : Nat → Fin 6) (red : Fin 6) :=
  ∃ side : Nat → Bool, ∀ u v, pos u → pos v → u ≠ v →
    g (fold u) = red → g (fold v) = red → g (fold (gap u v)) = red → side u ≠ side v

theorem heavy_selection {w g : Nat → Fin 6} (hc : Proper w)
    (sub : mixedLabels w ⊆ [x,y,z,t])
    (avail : ∀ u, Label u → MixedPairCore.Available 546 w u (g u))
    (hx : Pick x) (hy : Pick y) (ht : 1 ≤ t ∧ t ≤ 272) (ne : x ≠ y)
    (q : z = 182 ∨ t = 182) (xy : g x = g y) (xz : g x = g z) :
    ¬ Bipartite g (g x) := by
  let r := ColourPresence.encode (w 546)
  let F := fun a => r (g a)
  have eq (u : Nat) (hu : Label u) (v : Nat) (hv : Label v) (e : F u = F v) : g u = g v :=
    ColourPresence.encode_injective (avail _ hu).1 (avail _ hv).1 e
  have co : Covers F (mixedLabels w) := by
    intro u v s a b d e h tr
    exact covers_of_available hc avail (List.Subset.refl _)
      _ _ _ a b d (eq _ a _ b e) (eq _ b _ d h) tr
  have small : Label x := by unfold Pick at hx; unfold Label; omega
  have label (u : Nat) (p : pos u) : Label (fold u) := by
    unfold pos Label fold MixedPairCore.rep at *
    omega
  rintro ⟨side,cut⟩
  apply heavy co sub hx hy ht ne q (congrArg r xy) (congrArg r xz)
  refine ⟨side,?_⟩
  rintro u v ⟨pu,pv,m,cu,cv,ce⟩
  exact .inr (.inr (cut _ _ pu pv m (eq _ (label _ pu) _ small cu)
    (eq _ (label _ pv) _ small cv) (eq _ (label _ (gap_pos pu.2 pv.2 m)) _ small ce)))

end ClassicalSchur.Coupled.Three
