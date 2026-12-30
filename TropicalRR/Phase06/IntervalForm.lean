module
public import TropicalRR.Phase06.Chips
public import TropicalRR.Phase06.IntervalH1
public import TropicalRR.Phase06.Duality
public import TropicalRR.Phase05.Dimension
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {c : Chart X} {f : RationalFunction X}

theorem coverInterval (h : UnitInterval c) (x : X) : ∃ s ∈ c.dom, c.run s = x :=
  show x ∈ c.closedArc by rw [h.2.2]; trivial

theorem unitChips (g : IsMetricGraph X) (h : UnitInterval c) (s : ℝ) (hs : s ∈ c.dom) :
    ∃ f : RationalFunction X, (∀ t ∈ c.dom, f.val (c.run t) = min t s) ∧
      point c.src + principal f = point (c.run s) := by
  obtain ⟨z,a,d⟩ := coordinateExists g c h
  have b (x) : z.val x ∈ c.dom := by
    obtain ⟨t,ht,rfl⟩ := coverInterval h x
    rwa [a _ ht]
  obtain ⟨⟨_,path⟩,eq⟩ := oneModel h.1.1 h.2.2 (chartDist g h)
  change _ = oneEdge c _ _ at eq
  subst_vars
  let M : Model X := ⟨oneEdge c h.1.1 h.2.2,path⟩
  have o (x) (u : x ∈ c.openArc) : ¬Branch x := by
    have n : x ∉ M.verts := offArc M ⟨0,M.nonempty⟩ u
    obtain ⟨N,_,v,_⟩ := simpleRefinement M {x}
    have w : x ∈ N.verts := v (Finset.mem_singleton_self x)
    rw [branchNumber w,← markValence M N x w,Model.valence,ite_eq_right n]
    decide
  obtain ⟨k,p,e⟩ := chipFunction g h.1 o a b d hs
  exact ⟨k,fun t ht => by rw [p,a t ht],e⟩

theorem unitForm (g : IsMetricGraph X) (h : UnitInterval c)
    (m : FiniteSection (point c.src) f) :
    ∃ s ∈ c.dom, (∀ t ∈ c.dom, f.val (c.run t) = min t s + f.val c.src) ∧
      point c.src + principal f = point (c.run s) := by
  obtain ⟨x,e⟩ := chipOf m
  obtain ⟨s,hs,rfl⟩ := coverInterval h x
  obtain ⟨k,p,w⟩ := unitChips g h _ hs
  obtain ⟨a,r⟩ := samePrincipal (f := f) (z := k) (add_left_cancel (e.trans w.symm))
  have q : f.val c.src = a := by
    rw [r,Chart.src,p 0 (zeroDom _),min_eq_left hs.1,zero_add]
  exact ⟨s,hs,fun t ht => by rw [q,r,p t ht],e⟩

theorem normalizedUnit (g : IsMetricGraph X) (h : UnitInterval c) (f : RationalFunction X) :
    FiniteSection (point c.src) f ∧ f.val c.src = 0 ↔
      ∃ s ∈ c.dom, ∀ t ∈ c.dom, f.val (c.run t) = min t s := by
  constructor
  · rintro ⟨m,z⟩
    obtain ⟨s,a,v,_⟩ := unitForm g h m
    exact ⟨s,a,fun t ht => by rw [v t ht,z,add_zero]⟩
  rintro ⟨s,a,v⟩
  obtain ⟨k,p,e⟩ := unitChips g h s a
  have l : f = k := by
    apply Subtype.ext
    funext x
    obtain ⟨t,ht,rfl⟩ := coverInterval h x
    rw [p t ht,v t ht]
  refine ⟨?_,(v _ (zeroDom c)).trans (min_eq_left a.1)⟩
  rw [FiniteSection,l,e]
  exact pointNonneg _

theorem interpolateUnit (g : IsMetricGraph X) (h : UnitInterval c)
    {a s b : ℝ} (ha : a ∈ c.dom) (hs : s ∈ c.dom) (hb : b ∈ c.dom)
    (l : a < s) (r : s < b) (f : RationalFunction X) (m : FiniteSection (point c.src) f) :
    f.val (c.run s) = min (s-a+f.val (c.run a)) (f.val (c.run b)) := by
  obtain ⟨u,_,v,_⟩ := unitForm g h m
  rw [v _ ha,v _ hs,v _ hb]
  rcases le_total s u with k|k
  · rw [min_eq_left k,min_eq_left (l.le.trans k)]
    rw [min_eq_left (show s-a+(a+f.val c.src) ≤ min b u + f.val c.src by
      linarith [le_min r.le k])]
    linarith
  rw [min_eq_right k,min_eq_right (k.trans r.le)]
  exact (min_eq_right (by rcases min_choice a u with e|e <;> rw [e] <;> linarith)).symm

end TropicalRR.After036
