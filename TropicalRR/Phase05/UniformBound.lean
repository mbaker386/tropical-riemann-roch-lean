module
public import TropicalRR.Phase05.Slope
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

theorem positiveDegree (D : Divisor X) : 0 ≤ degree (positivePart D) :=
  degreeNonneg (show Effective (positivePart D) from le_sup_right)

theorem slopeLipschitz :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ (D : Divisor X)
    (f : RationalFunction X), FiniteSection D f →
      ∀ x y, |f.val x - f.val y| ≤ (degree (positivePart D) : ℝ) * dist x y := by
  intro X _ _ D f hf x y
  obtain ⟨M,m,A⟩ := f.property
  let B : ℝ := degree (positivePart D)
  have H (x y : X) (l : ℝ) (p : M.Chain x y l) :
      |f.val x - f.val y| ≤ B*l := by
    induction p with
    | nil => simp
    | @step l e s t hs ht _ ih =>
      have w : |(m e:ℝ)| ≤ B := by unfold B; exact_mod_cast affineBound hf A e
      have edge : |f.val ((M.edge e).run s) - f.val ((M.edge e).run t)| ≤ B*|t-s| := by
        rw [A e s hs,A e t ht,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_sub_comm t]
        exact mul_le_mul_of_nonneg_right w (abs_nonneg _)
      rw [mul_add]
      exact (abs_sub_le _ _ _).trans (add_le_add ih edge)
  obtain ⟨⟨l,p⟩,_,glb⟩ := M.pathMetric x y
  change _ ≤ B * _
  have b : 0 ≤ B := by unfold B; exact_mod_cast positiveDegree D
  rcases b.eq_or_lt with h|h
  · have k := H x y l p
    rw [← h,zero_mul] at k ⊢
    exact k
  rw [mul_comm,← div_le_iff₀ h]
  apply glb
  intro a ha
  rw [div_le_iff₀ h,mul_comm]
  exact H _ _ a ha

end TropicalRR.After026
