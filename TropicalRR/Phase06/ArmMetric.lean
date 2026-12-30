module
public import TropicalRR.Phase06.ArmCells

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {D : Divisor X} (S : Star D) {M : Model X}

theorem replacementMetric (a : S.center ∈ M.verts) (v : ∀ i, (S.arm i).dst ∈ M.verts)
    (C : Cells X) (f : newIndex S M ≃ C.Edge) (h : ∀ j, C.edge (f j) = chosenEdge S M j) :
    C.MetricByChains := by
  apply (characterize (linked C)).mpr
  intro z
  constructor
  · intro l
    rw [edgeIff]
    intro e
    obtain ⟨i,rfl⟩ := f.surjective e
    rw [h]
    exact fun s hs t ht => (lipIff.mp l _ _).trans (segmentBound (chosenSegment S M i) hs ht)
  intro l
  have w (j : newIndex S M) :
      ∀ s ∈ (chosenEdge S M j).dom, ∀ t ∈ (chosenEdge S M j).dom,
        |z ((chosenEdge S M j).run s) - z ((chosenEdge S M j).run t)| ≤ |s-t| := by
    rw [← h]
    exact edgeIff.mp l _
  apply (modelTest M z).mpr
  rw [edgeIff]
  intro e
  by_cases k : keep S M e
  · exact w (.inr ⟨e,k⟩)
  obtain ⟨i,_,q⟩ := onArm S a v k
  exact onSubarc (S.directions.1 i).1 (edgeSegment M e) q z (w (.inl i))

theorem replacementModel (g : IsMetricGraph X) :
    ∃ N : Model X, N.Simple ∧ Supports N D ∧ S.center ∈ N.verts ∧
      ∀ i, ∃ j, N.edge j = S.arm i := by
  let tips := Finset.univ.image (fun i => (S.arm i).dst)
  obtain ⟨M,s,b,_⟩ := simpleRefinement g.some (insert S.center (D.support ∪ tips))
  have a : S.center ∈ M.verts := b (Finset.mem_insert_self _ _)
  have v (i) : (S.arm i).dst ∈ M.verts := b (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  obtain ⟨C,p,f,h⟩ := armCells S a v
  let N : Model X := ⟨C,replacementMetric S a v C f h⟩
  change N.verts = _ at p
  refine ⟨N,?_,?_,?_,fun i => ⟨_,h (.inl i)⟩⟩
  · intro e k q
    obtain ⟨i,rfl⟩ := f.surjective e
    obtain ⟨j,rfl⟩ := f.surjective k
    change ({(C.edge (f i)).src,(C.edge (f i)).dst} : Set X) =
      {(C.edge (f j)).src,(C.edge (f j)).dst} at q
    rw [h,h] at q
    exact congrArg f (chosenSimple S s q)
  · intro x hx
    rw [p]
    exact Finset.mem_filter.mpr ⟨b (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)),
      fun i q => Finsupp.mem_support_iff.mp hx (S.clear i _ q).2⟩
  rw [p]
  exact Finset.mem_filter.mpr ⟨a,centerStays S⟩

end TropicalRR.After036
