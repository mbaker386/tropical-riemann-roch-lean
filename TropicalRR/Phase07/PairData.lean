module
public import TropicalRR.Local

@[expose] public section
noncomputable section
namespace TropicalRR.After044
universe u v

def equalizesAll {X : Type u} [MetricSpace X] (D : Divisor X)
    {N : Type v} [AddCommMonoid N] [Module T N] (a : Free X →ₗ[T] N) : Prop :=
  ∀ S : Star D, a.comp S.delete = a.comp S.keep

end TropicalRR.After044
