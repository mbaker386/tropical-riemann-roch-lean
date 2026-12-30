module
public import TropicalRR.Stars
public import TropicalRR.Phase05.Order
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {D : Divisor X}

theorem boundaryRelation (S : Star D) (n : Fin S.n → ℤ) (e : ∑ i, n i = D S.center + 1) :
    rawPoint D S.center + projection (starCon D) (endpointTerm S n) =
      projection (starCon D) (endpointTerm S n) := by
  unfold rawPoint
  rw [← map_add]
  apply Quotient.sound (s := (starCon D).toSetoid)
  exact fun _ h => h _ _ ⟨S,n,e,rfl,rfl⟩

theorem endpointAbsorb (S : Star D) (n m : Fin S.n → ℤ) (h : n ≤ m) :
    endpointTerm S m + endpointTerm S n = endpointTerm S n := by
  unfold endpointTerm
  rw [add_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul,MinTropical.add_eq_left (scalarLe.mpr
    (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (h i)) (S.arm i).pos.le))]

theorem smallerSum :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    (∀ S : Star D, ∀ n, (∑ i, n i) ≤ D S.center + 1 →
      rawPoint D S.center + projection (starCon D) (endpointTerm S n) =
        projection (starCon D) (endpointTerm S n)) := by
  intro X _ _ D S n hn
  let j : Fin S.n := ⟨0,S.pos⟩
  let c := D S.center + 1 - ∑ i, n i
  let m (i : Fin S.n) := n i + if i = j then c else 0
  have e : ∑ i, m i = D S.center + 1 := by
    simp only [m,Finset.sum_add_distrib]
    simp [c]
  have a : n ≤ m := by
    intro i
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr hn
    · exact le_rfl
  have q := congrArg (projection (starCon D)) (endpointAbsorb S n m a)
  rw [map_add] at q
  conv => lhs; rhs; rw [← q]
  rw [← add_assoc,boundaryRelation S m e,q]

theorem distinctBoundary :
  ∀ {X : Type u} [MetricSpace X] {D : Divisor X} (S : Star D)
    (n : Fin S.n → ℤ), (∑ k, n k) = D S.center + 1 →
    ∀ i j : Fin S.n, i ≠ j →
    ∃ m : Fin S.n → ℤ, (∑ k, m k) = D S.center + 1 ∧ m i = n i + 1 ∧
      m j = n j - 1 ∧ (∀ k, k ≠ i → k ≠ j → m k = n k) ∧
      (S.arm i).len * (n i : ℝ) ≠ (S.arm i).len * (m i : ℝ) := by
  intro X _ D S n e i j ne
  let m (k : Fin S.n) := n k + (if k = i then (1 : ℤ) else 0) -
    (if k = j then 1 else 0)
  have h : m i = n i + 1 := by simp [m,ne]
  refine ⟨m,?_,h,by simp [m,ne.symm],fun k a b => by simp [m,a,b],?_⟩
  · simp [m,Finset.sum_sub_distrib,Finset.sum_add_distrib,e]
  · rw [h]
    exact ne_of_lt (mul_lt_mul_of_pos_left (by exact_mod_cast Int.lt_succ (n i)) (S.arm i).pos)

end TropicalRR.After036
