module
public import TropicalRR.Phase05.UnitData

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X]

def TailAndCircle (arm loop : Chart X) : Prop :=
  Segment arm ∧ arm.len = 1 ∧ loop.src = arm.dst ∧ loop.dst = arm.dst ∧
  ContinuousOn loop.run loop.dom ∧ InjOn loop.run (Ico 0 loop.len) ∧
  (∀ a ∈ loop.dom, ∀ b ∈ loop.dom, a ≤ b →
    eVariationOn loop.run (Icc a b) = ENNReal.ofReal (b-a)) ∧
  arm.closedArc ∩ loop.closedArc = {arm.dst} ∧ arm.closedArc ∪ loop.closedArc = univ

end TropicalRR.After036
