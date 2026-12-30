module
public import TropicalRR.Phase06.LoopCells
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {a l : Chart X}

theorem cellOpen (C : Cells X) (h : ∀ e, Segment (C.edge e)) (e : C.Edge) :
    IsOpen (C.edge e).openArc := by
  let R := ⋃ f : {f : C.Edge // f ≠ e}, (C.edge f.val).closedArc
  have closed : IsClosed R :=
    isClosed_iUnion_of_finite fun f => (armCompact (h f.val)).isClosed
  have eq : (C.edge e).openArc = ((C.verts : Set X) ∪ R)ᶜ := by
    ext x
    constructor
    · intro hx
      have n : x ∉ C.verts := disjoint_left.mp (C.off e) hx
      rintro (v|p)
      · exact n v
      obtain ⟨f,t,ht,rfl⟩ := mem_iUnion.mp p
      exact f.property (uniqueEdge (C := C) ⟨_,interiorOf C f.val ht n,rfl⟩ hx)
    intro hx
    obtain ⟨f,hf⟩ := C.cover x (fun v => hx (.inl v))
    by_cases q : f = e
    · rwa [← q]
    exact (hx (.inr (mem_iUnion.mpr ⟨⟨f,q⟩,openInClosed _ hf⟩))).elim
  rw [eq]
  exact (C.verts.finite_toSet.isClosed.union closed).isOpen_compl

theorem segmentMetric (g : IsMetricGraph X) (C : Cells X) (h : ∀ e, Segment (C.edge e)) :
    C.MetricByChains := by
  apply (characterize (linked C)).mpr
  intro z
  constructor
  · intro l
    rw [edgeIff]
    exact fun e s hs t ht => (lipIff.mp l _ _).trans (segmentBound (h e) hs ht)
  intro k
  obtain ⟨M,_,v,_⟩ := simpleRefinement g.some C.verts
  apply (modelTest M z).mpr
  rw [edgeIff]
  intro e
  have m : (M.edge e).run ((M.edge e).len / 2) ∈ (M.edge e).openArc := ⟨_,midInt _,rfl⟩
  obtain ⟨i,w⟩ := C.cover _ (fun n => offArc M e m (v n))
  have u := armPiece M e (h i) (cellOpen C h i) (v (C.left_mem i)) (v (C.right_mem i))
    ⟨_,m,w⟩
  exact onSubarc (h i) (edgeSegment M e) u.2 z (edgeIff.mp k i)

theorem splitCircle (h : TailAndCircle a l) (s : l.interior) :
    Segment (l.before s) ∧ Segment (l.after s) := by
  obtain ⟨b,d⟩ := loopInj (tailShape h) s
  obtain ⟨_,_,_,_,c,_,v,_,_⟩ := h
  have p : (l.before s).dom ⊆ l.dom := Icc_subset_Icc le_rfl s.property.2.le
  let f (t : ℝ) := s.val + t
  have q : Monotone f := fun _ _ r => add_le_add_right r _
  have ct : Continuous f := continuous_const.add continuous_id
  refine ⟨⟨b,c.mono p,fun _ u _ w => v _ (p u) _ (p w)⟩,
    d,c.comp ct.continuousOn (fun _ u => afterDom s u),?_⟩
  intro x hx y hy xy
  have eq : f '' Icc x y = Icc (f x) (f y) :=
    Subset.antisymm (fun _ ⟨_,u,e⟩ => e ▸ ⟨q u.1,q u.2⟩)
      (intermediate_value_Icc xy ct.continuousOn)
  change eVariationOn (l.run ∘ f) _ = _
  rw [eVariationOn.comp_eq_of_monotoneOn _ f (q.monotoneOn _),eq,
    v _ (afterDom s hx) _ (afterDom s hy) (q xy)]
  simp

def tailModel (g : IsMetricGraph X) (h : TailAndCircle a l) (s : l.interior) : Model X where
  toCells := loopCells (tailShape h) s
  pathMetric := by
    apply segmentMetric g
    intro i
    change Fin 3 at i
    fin_cases i
    · exact h.1
    · exact (splitCircle h s).1
    exact (splitCircle h s).2

end TropicalRR.After036
