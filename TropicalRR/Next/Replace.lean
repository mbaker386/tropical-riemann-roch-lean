module
public import TropicalRR.Next.Mean
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {M N : Model X} (C : CutData M N) (D : Divisor X)

def stepRise (t : N.Height) (e : M.Edge) (j : Fin (innerCount C e+1)) :=
  spanLen C e j * (meanSlope C D t e + (offset C D e j : ℝ))

theorem totalRise (t : N.Height) (e : M.Edge) :
    ∑ j, stepRise C D t e j = t (oldNode C (M.finish e)) - t (oldNode C (M.start e)) := by
  simp only [stepRise,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,spanSum,meanIdentity]
  exact sub_add_cancel _ _

def Replaced (t u : N.Height) : Prop :=
  (restrictHeight (M := M) C.keeps u = restrictHeight C.keeps t) ∧
    ∀ e j, adjusted C D u e j = meanSlope C D t e

theorem replaceSlopes (t : N.Height) : ∃ u, Replaced C D t u := by
  let f := fun e i => t (oldNode C (M.start e)) + beforeSum (stepRise C D t e) i
  have l (e : M.Edge) : f e 0 = t (oldNode C (M.start e)) := by simp [f,beforeZero]
  have r (e : M.Edge) : f e (Fin.last _) = t (oldNode C (M.finish e)) := by
    unfold f
    rw [beforeLast,totalRise,add_sub_cancel]
  obtain ⟨u,h,w⟩ := assembleNodes C (restrictHeight C.keeps t) f l r
  refine ⟨u,h,?_⟩
  intro e j
  rw [adjusted,chainSlope,w,w]
  unfold f
  rw [beforeStep,← add_assoc,add_sub_cancel_left,stepRise,mul_div_cancel_left₀ _ (spanPos C e j).ne',
      add_sub_cancel_right]

variable {t u : N.Height}

theorem replacementGeneric (h : ∀ e, ∀ m : ℤ, meanSlope C D t e ≠ m)
    (a : Replaced C D t u) : Generic N u := by
  apply (genericChain C u).mpr
  intro e j m w
  apply h e (m-offset C D e j)
  rw [← a.2 e j,adjusted,w,Int.cast_sub]

theorem replacementSupport (g : Generic N u) (a : Replaced C D t u) :
    Supports M (b N D u) := by
  apply supportOld C (B := b N D u) (liftSupport _)
  intro e i
  rw [internalDrop C D g,adjustedCeil,adjustedCeil,a.2,a.2,sub_self]

theorem replacementCoarse (a : Replaced C D t u) (d : Supports M D)
    (h : ∀ e, ∀ m : ℤ, meanSlope C D t e ≠ m) :
    Generic M (restrictHeight C.keeps u) ∧
      b M D (restrictHeight C.keeps u) = b N D u := by
  have g : Generic M (restrictHeight C.keeps u) := by
    rw [a.1]
    intro e
    rw [← ordinaryMean C D d]
    exact h e
  refine ⟨g,(constantChain C g ?_ D d).2⟩
  intro e j
  have k := a.2 e j
  rw [adjusted,zeroOffset C D d,Int.cast_zero,sub_zero,ordinaryMean C D d] at k
  rwa [a.1]

end TropicalRR.Next
