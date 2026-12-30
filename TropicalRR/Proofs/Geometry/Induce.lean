module
public import TropicalRR.Proofs.Geometry.Mapping

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable {Y : Type v} [MetricSpace X] [MetricSpace Y]
variable (M : Model X) (N : Model Y) (τ : M.Vertex ≃ N.Vertex)
    (σ : M.Edge ≃ N.Edge) (r : M.Edge → Bool)

theorem inverseEnds (H : ∀ e, let d := (N.edge (σ e)).orient (r e)
    (τ (M.start e)).val = d.src ∧ (τ (M.finish e)).val = d.dst ∧ (M.edge e).len = d.len)
    (i : N.Edge) :
    let d := (M.edge (σ.symm i)).orient (r (σ.symm i))
    (τ.symm (N.start i)).val = d.src ∧ (τ.symm (N.finish i)).val = d.dst ∧
      (N.edge i).len = d.len := by
  obtain ⟨e,rfl⟩ := σ.surjective i
  rw [σ.symm_apply_apply]
  obtain ⟨a,b,c⟩ := H e
  have inv {x : M.Vertex} {y : N.Vertex} (h : (τ x).val = y.val) : (τ.symm y).val = x.val :=
    congrArg Subtype.val ((τ.symm_apply_eq.mpr (Subtype.ext h).symm))
  cases h : r e
  · rw [h] at a b c
    exact ⟨inv (x := M.start e) (y := N.start _) a,inv (x := M.finish e) (y := N.finish _) b,c.symm⟩
  rw [h] at a b c
  change _ = (N.edge (σ e)).flip.src at a
  change _ = (N.edge (σ e)).flip.dst at b
  rw [flipSrc] at a
  rw [flipDst] at b
  change _ = (M.edge e).flip.src ∧ _ = (M.edge e).flip.dst ∧ _
  rw [flipSrc,flipDst]
  exact ⟨inv (x := M.finish e) (y := N.start _) b,inv (x := M.start e) (y := N.finish _) a,c.symm⟩

end Geo
open Geo

theorem induceIsometry :
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (M : Model X) (N : Model Y) (τ : M.Vertex ≃ N.Vertex)
    (σ : M.Edge ≃ N.Edge) (r : M.Edge → Bool),
    (∀ e, let d := (N.edge (σ e)).orient (r e)
          (τ (M.start e)).val = d.src ∧ (τ (M.finish e)).val = d.dst ∧
          (M.edge e).len = d.len) →
    ∃ φ : X ≃ᵢ Y, (∀ x : M.Vertex, φ x.val = (τ x).val) ∧
      ∀ e, ((M.edge e).push φ).Agrees ((N.edge (σ e)).orient (r e)) := by
  intro X Y _ _ M N τ σ r H
  obtain ⟨φ,hv,f⟩ := realizeMap M N τ σ r H
  let s := fun i => r (σ.symm i)
  obtain ⟨ψ,_,g⟩ := realizeMap N M τ.symm σ.symm s (inverseEnds M N τ σ r H)
  have left := inverseCharts M N σ r φ ψ f g
  have right : Function.RightInverse ψ φ := by
    apply inverseCharts N M σ.symm s ψ φ g
    intro i
    simpa only [s,Equiv.symm_symm,σ.symm_apply_apply] using f i
  have iso : Isometry φ := by
    apply Isometry.of_dist_eq
    intro x y
    apply le_antisymm (mapBound M N σ r φ f x y)
    have k := mapBound N M σ.symm s ψ g (φ x) (φ y)
    rwa [left x,left y] at k
  exact ⟨⟨⟨φ,ψ,left,right⟩,iso⟩,hv,f⟩

end TropicalRR
