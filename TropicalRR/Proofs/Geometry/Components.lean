module
public import TropicalRR.Proofs.Geometry.Edge
import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable [MetricSpace X] (M : Model X) (e : M.Edge)

theorem compactArc : IsCompact (M.edge e).closedArc :=
  isCompact_Icc.image_of_continuousOn (chartLip M e).continuousOn

theorem closureArc : closure (M.edge e).openArc = (M.edge e).closedArc := by
  refine le_antisymm (closure_minimal (openInClosed _) (compactArc M e).isClosed) ?_
  have h : closure (M.edge e).interior = (M.edge e).dom := closure_Ioo (M.edge e).pos.ne
  have c : ContinuousOn (M.edge e).run (closure (M.edge e).interior) := by
    rw [h]; exact (chartLip M e).continuousOn
  intro x hx
  apply c.image_closure
  rw [h]
  exact hx

omit [MetricSpace X] in
theorem diffEnds {c : Chart X} {x : X} (h : x ∈ c.closedArc) (out : x ∉ c.openArc) :
    x = c.src ∨ x = c.dst := by
  obtain ⟨s,hs,rfl⟩ := h
  rcases splitDom hs with rfl|rfl|i
  · exact .inl rfl
  · exact .inr rfl
  exact (out ⟨_,i,rfl⟩).elim

theorem offArc {x : X} (hx : x ∈ (M.edge e).openArc) : x ∉ M.verts :=
  disjoint_left.mp (M.off e) hx

theorem openAt {x : X} (hx : x ∈ (M.edge e).closedArc) (hv : x ∉ M.verts) :
    x ∈ (M.edge e).openArc := by
  obtain ⟨s,hs,rfl⟩ := hx
  exact ⟨s,interiorOf M.toCells e hs hv,rfl⟩

theorem arcOpen : IsOpen (M.edge e).openArc := by
  let R := ⋃ f : {f : M.Edge // f ≠ e}, (M.edge f.val).closedArc
  have closed : IsClosed R := isClosed_iUnion_of_finite fun f => (compactArc M f.val).isClosed
  have eq : (M.edge e).openArc = ((M.verts : Set X) ∪ R)ᶜ := by
    ext x
    constructor
    · intro hx
      rintro (v|h)
      · exact offArc M e hx v
      obtain ⟨f,hf⟩ := mem_iUnion.mp h
      exact f.property (uniqueEdge (C := M.toCells) (openAt M _ hf (offArc M e hx)) hx)
    intro hx
    obtain ⟨f,hf⟩ := M.cover x (fun v => hx (.inl v))
    by_cases eq : f = e
    · rwa [← eq]
    exact (hx (.inr (mem_iUnion.mpr ⟨⟨f,eq⟩,openInClosed _ hf⟩))).elim
  rw [eq]
  exact (M.verts.finite_toSet.isClosed.union closed).isOpen_compl

theorem componentEq (x : X) (hx : x ∈ (M.edge e).openArc) :
    connectedComponentIn (↑M.verts : Set X)ᶜ x = (M.edge e).openArc := by
  have h : (M.edge e).openArc ⊆ (↑M.verts : Set X)ᶜ := fun _ => offArc M e
  have pre : IsPreconnected (M.edge e).openArc :=
    isPreconnected_Ioo.image _ ((chartLip M e).continuousOn.mono Ioo_subset_Icc_self)
  refine le_antisymm ?_ (pre.subset_connectedComponentIn hx h)
  apply IsPreconnected.subset_left_of_subset_union (arcOpen M e)
    (compactArc M e).isClosed.isOpen_compl (disjoint_compl_right.mono_left (openInClosed _))
    _ ⟨x,mem_connectedComponentIn (h hx),hx⟩ isPreconnected_connectedComponentIn
  intro y hy
  by_cases hy' : y ∈ (M.edge e).closedArc
  · exact .inl (openAt M e hy' (connectedComponentIn_subset _ _ hy))
  exact .inr hy'

theorem uniqueOpen (x : X) (hx : x ∉ M.verts) : ∃! f, x ∈ (M.edge f).openArc := by
  obtain ⟨f,hf⟩ := M.cover _ hx
  exact ⟨f,hf,fun _ h => uniqueEdge (C := M.toCells) h hf⟩

end Geo
open Geo

theorem components :
  ∀ {X : Type u} [MetricSpace X] (M : Model X),
    (∀ x ∉ M.verts, ∃! e : M.Edge, x ∈ (M.edge e).openArc) ∧
    ∀ e : M.Edge, closure (M.edge e).openArc = (M.edge e).closedArc ∧
      ∀ x ∈ (M.edge e).openArc,
        connectedComponentIn (↑M.verts : Set X)ᶜ x = (M.edge e).openArc := by
  intro X _ M
  exact ⟨uniqueOpen M,fun e => ⟨closureArc M e,componentEq M e⟩⟩

end TropicalRR
