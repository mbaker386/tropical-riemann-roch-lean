module
public import TropicalRR.Next.AffineHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable {n : ℕ} {A : Type v} [AddCommMonoid A]

def beforeSum (a : Fin n → A) (i : Fin (n+1)) : A :=
  ∑ j : Fin n, if j.val < i.val then a j else 0

theorem beforeZero (a : Fin n → A) : beforeSum a 0 = 0 := by simp [beforeSum]

theorem beforeLast (a : Fin n → A) : beforeSum a (Fin.last _) = ∑ j, a j :=
  Finset.sum_congr rfl (fun i _ => ite_eq_left i.isLt)

theorem beforeStep (a : Fin n → A) (i : Fin n) :
    beforeSum a i.succ = beforeSum a i.castSucc + a i := by
  have e (j : Fin n) :
      (if j.val < i.succ.val then a j else 0) =
      (if j.val < i.castSucc.val then a j else 0) + if i = j then a j else 0 := by
    by_cases h : i = j
    · subst j; simp
    have t : j.val < i.succ.val ↔ j.val < i.castSucc.val := by
      simp only [Fin.val_succ,Fin.val_castSucc]
      have q : i.val ≠ j.val := fun eq => h (Fin.ext eq)
      omega
    simp only [t,ite_eq_right h,add_zero]
  unfold beforeSum
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]

variable [MetricSpace X] {M N : Model X} (C : CutData M N) (D : Divisor X)

def offset (e : M.Edge) := beforeSum (fun i => D (cutNode C e i).val)

def adjusted (t : N.Height) (e : M.Edge) (j : Fin (innerCount C e+1)) :=
  chainSlope C t e j - (offset C D e j : ℝ)

def adjustedCeil (t : N.Height) (e : M.Edge) (j : Fin (innerCount C e+1)) :=
  ⌈adjusted C D t e j⌉

theorem subtractOffset (t : N.Height) (e : M.Edge) (j : Fin (innerCount C e+1)) :
    adjustedCeil C D t e j = chainCeil C t e j - offset C D e j := by
  rw [adjustedCeil,adjusted,Int.ceil_sub_intCast,chainCeil]

theorem internalDrop {t : N.Height} (g : Generic N t) (e : M.Edge) (i : Fin (innerCount C e)) :
    b N D t (cutNode C e i).val =
      adjustedCeil C D t e i.castSucc - adjustedCeil C D t e i.succ := by
  rw [defectJoint C D g,subtractOffset,subtractOffset,offset,beforeStep]
  omega

def offsetTotal (e : M.Edge) := ∑ j, spanLen C e j * (offset C D e j : ℝ)

def meanSlope (t : N.Height) (e : M.Edge) :=
  (t (oldNode C (M.finish e)) - t (oldNode C (M.start e)) - offsetTotal C D e) / (M.edge e).len

theorem meanIdentity (t : N.Height) (e : M.Edge) :
    (M.edge e).len * meanSlope C D t e =
      t (oldNode C (M.finish e)) - t (oldNode C (M.start e)) - offsetTotal C D e :=
  mul_div_cancel₀ _ (M.edge e).pos.ne'

theorem weighted (t : N.Height) (e : M.Edge) :
    ∑ j, spanLen C e j * adjusted C D t e j = (M.edge e).len * meanSlope C D t e := by
  rw [meanIdentity,offsetTotal]
  simp only [adjusted,mul_sub,Finset.sum_sub_distrib]
  congr 1
  have w := alongSum (fun i => t (node C e i))
  rw [nodeFirst,nodeLast] at w
  simp only [chainSlope,mul_div_cancel₀ _ (spanPos C e _).ne']
  rw [← neg_sub (t (oldNode C (M.start e))) _,← w,← Finset.sum_neg_distrib]
  simp only [neg_sub]

theorem zeroOffset (d : Supports M D) (e : M.Edge) (j : Fin (innerCount C e+1)) :
    offset C D e j = 0 := by
  unfold offset beforeSum
  apply Finset.sum_eq_zero
  intro i _
  simp [supportIff.mp d _ (jointOff C e i)]

theorem ordinaryMean (d : Supports M D) (t : N.Height) (e : M.Edge) :
    meanSlope C D t e = slope M (restrictHeight C.keeps t) e := by
  simp only [meanSlope,offsetTotal,zeroOffset C D d,Int.cast_zero,mul_zero,
    Finset.sum_const_zero,sub_zero]
  rfl

end TropicalRR.Next
