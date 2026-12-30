module
public import TropicalRR.Next.Vertices

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open TropicalRR.Next
open scoped Classical
universe u

theorem minimumTestDegree {X : Type u} [MetricSpace X] (g : IsMetricGraph X)
    {D E : Divisor X} (h : MinTest D E) : degree E = (tau D : ℤ) := by
  obtain ⟨F, hF, dF⟩ := testAttained g D
  exact (le_antisymm (h.2 F hF.1) (hF.2 E h.1)).trans dF

theorem rankFormulaFromHeights :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X),
    rank D - rank (canonical g - D) = degree D + 1 - genus g := by
  intro X _ g D
  let M : Model X := Classical.choice g
  obtain ⟨N, _, h, _, d, _, _⟩ := supportingRefinement M D 0 0
  obtain ⟨t, ht, _, _, _, hpos, hneg⟩ :=
    simultaneousOnSubdivision g M N h D d
  have hd := (partsDegree (b N D t)).trans (complement g N D d t ht).1
  rw [minimumTestDegree g hpos, minimumTestDegree g hneg] at hd
  unfold rank
  omega

end TropicalRR.After026
