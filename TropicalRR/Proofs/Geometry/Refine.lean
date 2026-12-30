module
public import TropicalRR.Proofs.Geometry.Cut
public import TropicalRR.Proofs.Geometry.Match

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable [MetricSpace X] {M N P : Model X}

/-- Replace each forward piece with the uniquely matched oriented chart. -/
def rematch (C : CutData M P) (rev : ∀ e j, C.rev e j = false) (S : SameCells P N) :
    CutData M N where
  keeps := by rw [← S.vertices]; exact C.keeps
  cuts := C.cuts
  index := C.index.trans S.index
  rev e j := S.rev (C.index ⟨e,j⟩)
  length_eq e j := by
    have h := (S.eq_on (C.index ⟨e,j⟩)).1
    rw [orientLen,C.length_eq] at h
    exact h.symm
  eq_on e j t ht := by
    have a := C.eq_on e j t ht
    rw [rev] at a
    have m : t ∈ (P.edge (C.index ⟨e,j⟩)).dom := by rw [Chart.dom,C.length_eq]; exact ht
    exact ((S.eq_on _).2 t m).symm.trans a

end Geo
open Geo
open scoped Classical

theorem cutDataOfSubset :
  ∀ {X : Type u} [MetricSpace X] (M N : Model X), Refines N M →
    ∃ C : CutData M N, ∀ e,
      (∑ j, (N.edge (C.index ⟨e,j⟩)).len) = (M.edge e).len := by
  intro X _ M N h
  obtain ⟨P,v,C,r,_⟩ := cut M N.verts
  rw [Finset.union_eq_right.mpr (show M.verts ⊆ N.verts from h)] at v
  obtain ⟨S⟩ := (sameVertices P N v).1
  exact ⟨rematch C r S,sumLength _⟩

theorem commonRefinement :
  ∀ {X : Type u} [MetricSpace X] (M N : Model X),
    ∃ P : Model X, P.verts = M.verts ∪ N.verts ∧
      Nonempty (CutData M P) ∧ Nonempty (CutData N P) := by
  intro X _ M N
  obtain ⟨P,v,C,_,_⟩ := cut M N.verts
  have n : Refines P N := by unfold Refines; rw [v]; exact Finset.subset_union_right
  obtain ⟨D,_⟩ := cutDataOfSubset N P n
  exact ⟨P,v,⟨C⟩,⟨D⟩⟩

end TropicalRR
