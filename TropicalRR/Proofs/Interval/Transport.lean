module
public import TropicalRR.Proofs.Interval.Coefficient
public import TropicalRR.Proofs.Interval.Partitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace TropicalRR.I01
open Set TropicalRR.Interval
variable {L z t : ℝ} {f : ℝ → ℝ}

theorem beforeVals (hz : z < L) (pl : IntegralPL z f) (ht : t ∈ Icc 0 z) :
    leftVal z f t = leftVal L f t ∧
    (t < z → rightVal z f t = rightVal L f t) := by
  constructor
  · rcases ht.1.eq_or_lt with e|e
    · subst t
      rw [leftZero,leftZero]
    obtain ⟨r,hr,_,le,h⟩ := leftAt pl ⟨e,ht.2⟩
    exact (leftVal_eq ⟨r,hr,ht.2.trans hz.le,le,h⟩).symm
  · intro lt
    obtain ⟨r,hr,_,le,h⟩ := rightAt pl ⟨ht.1,lt⟩
    exact (rightVal_eq ⟨r,hr,ht.1,le.trans hz.le,h⟩).symm

theorem afterVals (hz : 0 < z) (pl : IntegralPL (L-z) (fun s => f (z+s)))
    (ht : t ∈ Icc z L) :
    rightVal (L-z) (fun s => f (z+s)) (t-z) = rightVal L f t ∧
    (z < t → leftVal (L-z) (fun s => f (z+s)) (t-z) = leftVal L f t) := by
  constructor
  · rcases ht.2.eq_or_lt with e|e
    · subst t
      rw [rightEnd,rightEnd]
    obtain ⟨r,hr,_,le,h⟩ :=
      rightAt pl (show t-z ∈ Ico 0 (L-z) from ⟨sub_nonneg.mpr ht.1,by linarith⟩)
    symm
    apply rightVal_eq
    refine ⟨r,hr,hz.le.trans ht.1,by linarith,?_⟩
    intro u hu
    simpa only [show z+(t-z+u) = t+u by ring,add_sub_cancel] using h u hu
  · intro lt
    obtain ⟨r,hr,_,le,h⟩ :=
      leftAt pl (show t-z ∈ Ioc 0 (L-z) from ⟨sub_pos.mpr lt, by linarith [ht.2]⟩)
    symm
    apply leftVal_eq
    refine ⟨r,hr,ht.2,by linarith,?_⟩
    intro u hu
    simpa only [show z+(t-z-u) = t-u by ring,add_sub_cancel] using h u hu

theorem flipVals (pl : IntegralPL L f) (ht : t ∈ Icc 0 L) :
    leftVal L (fun s => f (L-s)) (L-t) = rightVal L f t ∧
    rightVal L (fun s => f (L-s)) (L-t) = leftVal L f t := by
  constructor
  · rcases ht.2.eq_or_lt with e|e
    · subst t
      rw [sub_self,leftZero,rightEnd]
    obtain ⟨r,hr,_,le,h⟩ := rightAt pl ⟨ht.1,e⟩
    apply leftVal_eq
    refine ⟨r,hr,sub_le_self _ ht.1,by linarith,?_⟩
    intro u hu
    simpa only [show L-(L-t-u) = t+u by ring,sub_sub_cancel] using h u hu
  · rcases ht.1.eq_or_lt with e|e
    · subst t
      rw [sub_zero,rightEnd,leftZero]
    obtain ⟨r,hr,_,le,h⟩ := leftAt pl ⟨e,ht.2⟩
    apply rightVal_eq
    refine ⟨r,hr,sub_nonneg.mpr ht.2,by linarith,?_⟩
    intro u hu
    simpa only [show L-(L-t+u) = t-u by ring,sub_sub_cancel] using h u hu

end TropicalRR.I01
