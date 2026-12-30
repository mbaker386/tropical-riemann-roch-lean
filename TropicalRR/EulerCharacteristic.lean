module
public import TropicalRR.Phase06.Index

@[expose] public section
namespace TropicalRR
universe u

/-- The Euler characteristic of a divisor on a metric graph.
The index formula gives finite values for both evaluation dimensions.
Their difference is taken in the integers, so it can be negative. -/
theorem eulerCharacteristic {X : Type u} [MetricSpace X]
    (g : IsMetricGraph X) (D : Divisor X) :
    ∃ p q : ℕ, h0 D = (p : ℕ∞) ∧ h1 D = (q : ℕ∞) ∧
      (p : ℤ) - (q : ℤ) = degree D + 1 - genus g := by
  obtain ⟨M, _, _, _, d, _, _⟩ := Next.supportingRefinement g.some D 0 0
  obtain ⟨p, q, a, b, e, _⟩ := After036.indexFormula g M D d
  exact ⟨p, q, a, b, e⟩

end TropicalRR
