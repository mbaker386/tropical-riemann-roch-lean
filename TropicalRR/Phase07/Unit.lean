module
public import TropicalRR.Phase07.Discrete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

theorem ceilDifference (x y : ℝ) :
    ⌈y-x⌉ = ⌊y⌋ - ⌊x⌋ + if Int.fract x < Int.fract y then 1 else 0 := by
  have a := Int.fract_nonneg x
  have b := Int.fract_nonneg y
  have c := Int.fract_lt_one x
  have d := Int.fract_lt_one y
  rw [show y-x = ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) + (Int.fract y - Int.fract x) by
    simp only [Int.fract, Int.cast_sub]; ring,Int.ceil_intCast_add]
  congr 1
  split <;> apply Int.ceil_eq_iff.mpr <;> push_cast <;> constructor <;> linarith

theorem floorDifference (x y : ℝ) : ⌊y⌋ - ⌊x⌋ ≤ ⌈y-x⌉ := by
  rw [ceilDifference]
  split <;> omega

variable [MetricSpace X] {M : Model X}

theorem ceilingInt (u : UnitLength M) (a : M.Vertex → ℤ) (x : M.Vertex) :
    ceilingSum M (fun v => (a v : ℝ)) x = -(incidence M).laplacian a x := by
  rw [ceilingSum,Incidence.laplacian,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [incidence,slope,u e,div_one,neg_sub]
  simp only [← Int.cast_sub,Int.ceil_intCast]
  by_cases h : M.start e = x <;> by_cases k : M.finish e = x <;> simp [h,k]

theorem ceilingFloor (u : UnitLength M) (t : M.Height) (x : M.Vertex) :
    -(incidence M).laplacian (fun v => ⌊t v⌋) x ≤ ceilingSum M t x := by
  rw [ceilingSum,Incidence.laplacian,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro e _
  simp only [incidence,slope,u e,div_one,neg_sub,neg_add]
  apply add_le_add
  · by_cases h : M.start e = x
    · simpa only [h,ite_true,neg_sub] using floorDifference (t x) (t (M.finish e))
    simp [h]
  by_cases h : M.finish e = x
  · simpa only [h,ite_true,neg_sub] using floorDifference (t x) (t (M.start e))
  simp [h]

theorem sharpUnit (a b : ℤ) (s : ℝ) :
    Interval.sharp 1 a b s = (a:ℝ) + ((b-a:ℤ):ℝ) * s := by
  simp only [Interval.sharp,Interval.secant,div_one,neg_sub]
  simp only [← Int.cast_sub,Int.ceil_intCast]
  rw [show (b:ℝ) + ((a-b:ℤ):ℝ) * (1-s) = (a:ℝ) + ((b-a:ℤ):ℝ)*s by push_cast; ring,
    min_self]

theorem interpolationAndFloor :
  ∀ {Y : Type u} [MetricSpace Y] (G : Model Y), UnitLength G → ∀ A : G.Vertex → ℤ,
    (∀ a : G.Vertex → ℤ, (∀ v, 0 ≤ A v + (incidence G).laplacian a v) →
      ∃ f : RationalFunction Y, FiniteSection (liftVertices G A) f ∧
        ExtendsHeight G (fun v => (a v : ℝ)) f.val ∧
        AffineOnModel G f.val (fun e => a (G.finish e) - a (G.start e))) ∧
    (∀ t : G.Height, ∀ f : RationalFunction Y, FiniteSection (liftVertices G A) f →
      ExtendsHeight G t f.val → ∀ v, 0 ≤ A v + (incidence G).laplacian (fun w => ⌊t w⌋) v) := by
  intro Y _ G u A
  constructor
  · intro a h
    obtain ⟨f,p,q,_,_,ok⟩ :=
      (extension G _ (liftSupport A) (fun x => (a x : ℝ))).2.1
    refine ⟨f,ok (fun x => ?_),q,?_⟩
    · rw [ceilingInt u,liftValue]
      exact neg_le_iff_add_nonneg.mpr (h x)
    intro e s hs
    rw [p e s hs,u e,sharpUnit]
    exact congrArg (fun z => z + ((a (G.finish e)-a (G.start e):ℤ):ℝ)*s) (q (G.start e)).symm
  intro t f h a x
  have k := (ceilingFloor u t x).trans ((extension G _ (liftSupport A) t).1.mp ⟨f,h,a⟩ x)
  rw [liftValue] at k
  omega

theorem unitEmpty :
  ∀ {Y : Type u} [MetricSpace Y] (G : Model Y), UnitLength G → ∀ A : G.Vertex → ℤ,
    (incidence G).discreteEmpty A ↔ EmptySystem (liftVertices G A) := by
  intro Y _ G u A
  obtain ⟨i,j⟩ := interpolationAndFloor G u A
  apply not_congr
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨f,w,_⟩ := i a h
    exact ⟨f,w⟩
  rintro ⟨f,h⟩
  exact ⟨_,j (fun x => f.val x.val) f h (fun _ => rfl)⟩

end TropicalRR.After044
