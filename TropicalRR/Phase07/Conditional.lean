module
public import TropicalRR.Next.Counts

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

theorem incrementSingle (χ : Divisor X → ℤ) (h : ∀ D x, χ (D + point x) = χ D + 1)
    (D : Divisor X) (x : X) (n : ℤ) : χ (D + Finsupp.single x n) = χ D + n := by
  unfold point at h
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Finsupp.single_add,← add_assoc,h,ih,add_assoc]
  | pred i ih =>
    rw [Finsupp.single_sub,← add_sub_assoc]
    have a := h (D + Finsupp.single x (-(i:ℤ)) - Finsupp.single x 1) x
    rw [sub_add_cancel,ih] at a
    omega

theorem conditionalIndex :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (χ : Divisor X → ℤ),
    (∀ (D : Divisor X) (x : X), χ (D + point x) = χ D + 1) →
    (∀ D, χ (canonical g - D) = -χ D) →
    ∀ D, χ D = degree D + 1 - genus g := by
  intro Y _ g χ inc skew
  have linear (D : Divisor Y) : χ D = χ 0 + degree D := by
    induction D using Finsupp.induction with
    | zero => simp [degree]
    | single_add x n F _ _ ih =>
      rw [add_comm,incrementSingle χ inc,ih]
      unfold degree
      rw [map_add,Finsupp.degree_single,add_assoc]
  have k := skew 0
  rw [sub_zero,linear (canonical g)] at k
  have d : degree (canonical g) = 2 * genus g - 2 := canonDegree (Classical.choice g)
  intro D
  rw [linear]
  omega

end TropicalRR.After044
