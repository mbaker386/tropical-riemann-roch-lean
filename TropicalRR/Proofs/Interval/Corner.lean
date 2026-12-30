module
public import TropicalRR.Proofs.Interval.Partitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace TropicalRR.I01
open Set TropicalRR.Interval
variable {L x z : ℝ} {f : ℝ → ℝ} {i j : ℤ}

theorem coefficient_iff (hl : leftOut L f x i) (hr : rightOut L f x j) (n : ℤ) :
    InteriorCoeff L f x n ↔ n = -(i+j) := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    rw [uniqueLeft ha hl,uniqueRight hb hr]
  · exact fun h => ⟨i,j,hl,hr,h⟩

theorem cornerPL (hz : z ∈ Ioo 0 L)
    (l : ∀ y ∈ Icc 0 z, f y = f 0 + (i : ℝ)*(y-0))
    (r : ∀ y ∈ Icc z L, f y = f z + (j : ℝ)*(y-z)) : IntegralPL L f := by
  apply fromBreaks (hz.1.trans hz.2) {z}
  intro a b ha hab hb gap
  by_cases h : b ≤ z
  · refine ⟨i,?_⟩
    rintro y ⟨u,v⟩
    have h₁ := l y ⟨ha.trans u,v.trans h⟩
    have h₂ := l a ⟨ha,hab.le.trans h⟩
    linarith
  · have hh : z ≤ a := le_of_not_gt (fun w =>
      gap z (Finset.mem_singleton_self z) ⟨w,lt_of_not_ge h⟩)
    refine ⟨j,?_⟩
    rintro y ⟨u,v⟩
    have h₁ := r y ⟨hh.trans u,v.trans hb⟩
    have h₂ := r a ⟨hh,hab.le.trans hb⟩
    linarith

theorem cornerCoeff (hz : z ∈ Ioo 0 L)
    (l : ∀ y ∈ Icc 0 z, f y = f 0 + (i : ℝ)*(y-0))
    (r : ∀ y ∈ Icc z L, f y = f z + (j : ℝ)*(y-z))
    (hx : x ∈ Ioo 0 L) (n : ℤ) :
    InteriorCoeff L f x n ↔ n = if x = z then i-j else 0 := by
  rcases lt_trichotomy x z with h|rfl|h
  · rw [coefficient_iff (affineLeft le_rfl hz.2.le l ⟨hx.1,h.le⟩)
        (affineRight le_rfl hz.2.le l ⟨hx.1.le,h⟩), ite_eq_right h.ne, neg_add_cancel, neg_zero]
  · rw [coefficient_iff (affineLeft le_rfl hx.2.le l ⟨hx.1,le_rfl⟩)
        (affineRight hx.1.le le_rfl r ⟨le_rfl,hx.2⟩), ite_eq_left rfl]
    ring_nf
  · rw [coefficient_iff (affineLeft hz.1.le le_rfl r ⟨h,hx.2.le⟩)
        (affineRight hz.1.le le_rfl r ⟨h.le,hx.2⟩), ite_eq_right h.ne', neg_add_cancel, neg_zero]

end TropicalRR.I01
