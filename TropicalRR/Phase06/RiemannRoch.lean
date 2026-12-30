module
public import TropicalRR.Phase06.Index

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

theorem riemannRoch :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X),
    rank D - rank (canonical g - D) = degree D + 1 - genus g := by
  intro X _ g D
  obtain ⟨M,_,_,_,d,_,_⟩ := supportingRefinement g.some D 0 0
  obtain ⟨p,q,a,b,e,_⟩ := indexFormula g M D d
  have hp : tau D = p :=
    Nat.cast_injective (R := ℕ∞) ((evaluationDimension_eq_rank_add_one g D).1.symm.trans a)
  have hq : tau (canonical g-D) = q :=
    Nat.cast_injective (R := ℕ∞) (((evaluationDimension_eq_rank_add_one g _).1.symm.trans
      (serreDuality g D).1.symm).trans b)
  unfold rank
  rw [hp,hq]
  omega

end TropicalRR.After036
