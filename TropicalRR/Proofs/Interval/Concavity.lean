module
public import TropicalRR.Proofs.Interval.Germs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

public section
namespace TropicalRR.I01
open Set TropicalRR.Interval
variable {L a b x : ℝ} {g : ℝ → ℝ}

theorem minimumLines (u v A B : ℝ) :
    ConcaveOn ℝ (Icc 0 L) (fun t => min (A + u*t) (B + v*(L-t))) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ r s hr hs hsum
  simp only [smul_eq_mul]
  apply le_min
  · calc
      _ ≤ r * (A + u*x) + s * (A + u*y) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hr)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
      _ = _ := by linear_combination A * hsum
  · calc
      _ ≤ r * (B + v*(L-x)) + s * (B + v*(L-y)) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hr)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hs)
      _ = _ := by linear_combination (B + v*L) * hsum

theorem secant_mul (hL : 0 < L) : secant L a b * L = b - a :=
  div_mul_cancel₀ _ hL.ne'

theorem chord (hL : 0 < L) (h : ConcaveExtension L a b g)
    (hx : x ∈ Icc 0 L) : a + secant L a b * x ≤ g x := by
  have H := h.2.2.2.2 (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le)
    (sub_nonneg.mpr ((div_le_one hL).mpr hx.2)) (div_nonneg hx.1 hL.le)
    (sub_add_cancel 1 (x/L))
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ x hL.ne', h.1, h.2.1] at H
  calc
    _ = (1-x/L)*a+(x/L)*b := by unfold secant; ring
    _ ≤ _ := H

theorem compareEnds (hL : 0 < L) (h : ConcaveExtension L a b g) (m n : ℤ)
    (hr : rightOut L g 0 m) (hl : leftOut L g L n) :
    ⌈secant L a b⌉ ≤ m ∧ ⌈-secant L a b⌉ ≤ n := by
  constructor
  · obtain ⟨r,pos,_,le,eq⟩ := hr
    rw [zero_add] at le
    have H := chord hL h ⟨pos.le,le⟩
    have e := eq r ⟨pos.le,le_rfl⟩
    rw [zero_add,h.1] at e
    exact Int.ceil_le.mpr (le_of_mul_le_mul_right (by linarith only [H,e]) pos)
  · obtain ⟨r,pos,_,le,eq⟩ := hl
    have H := chord hL h (show L-r ∈ Icc 0 L from ⟨sub_nonneg.mpr le,sub_le_self _ pos.le⟩)
    have e := eq r ⟨pos.le,le_rfl⟩
    rw [h.2.1] at e
    exact Int.ceil_le.mpr (le_of_mul_le_mul_right
      (by linarith only [H,e,secant_mul (a := a) (b := b) hL]) pos)

theorem interiorNonneg (h : ConcaveExtension L a b g) (hx : x ∈ Ioo 0 L) :
    ∃ k, InteriorCoeff L g x k ∧ 0 ≤ k := by
  obtain ⟨l,hl⟩ := hasLeft h.2.2.1 (show x ∈ Ioc 0 L from ⟨hx.1,hx.2.le⟩)
  obtain ⟨r,hr⟩ := hasRight h.2.2.1 (show x ∈ Ico 0 L from ⟨hx.1.le,hx.2⟩)
  refine ⟨-(l+r),⟨l,r,hl,hr,rfl⟩,?_⟩
  obtain ⟨s,hs,_,ls,el⟩ := hl
  obtain ⟨t,ht,_,rt,er⟩ := hr
  let d := min s t
  have hd : 0 < d := lt_min hs ht
  have ds : d ≤ s := min_le_left _ _
  have dt : d ≤ t := min_le_right _ _
  have u : x-d ∈ Icc 0 L := ⟨by linarith,by linarith⟩
  have v : x+d ∈ Icc 0 L := ⟨by linarith,by linarith⟩
  have mid := h.2.2.2.2 u v (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1/2*(x-d)+1/2*(x+d)=x by ring,
    el d ⟨hd.le,ds⟩,er d ⟨hd.le,dt⟩] at mid
  have w : (l : ℝ) + (r : ℝ) ≤ 0 :=
    le_of_mul_le_mul_right (by linarith only [mid]) hd
  exact neg_nonneg.mpr (by exact_mod_cast w)

end TropicalRR.I01
