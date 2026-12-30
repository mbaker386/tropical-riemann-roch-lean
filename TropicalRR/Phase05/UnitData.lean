module
public import TropicalRR.Divisors

@[expose] public section
namespace TropicalRR.After026
open Set
universe u
variable {X : Type u} [MetricSpace X]

def UnitInterval (c : Chart X) : Prop :=
  Segment c ∧ c.len = 1 ∧ c.closedArc = univ

end TropicalRR.After026
