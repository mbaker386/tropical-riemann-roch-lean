module
public import TropicalRR.Phase06.IntervalForm
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {c : Chart X}

theorem zeroSection (g : IsMetricGraph X) {D : Divisor X} (m : Effective D) :
    ∃ k : RationalFunction X, FiniteSection D k ∧ ∀ x, k.val x = 0 := by
  obtain ⟨k,e,w⟩ := rationalConst g 0
  exact ⟨k,by rw [FiniteSection,w,add_zero]; exact m,e⟩

theorem unitRank (g : IsMetricGraph X) (h : UnitInterval c) :
    rank (point c.src) = 1 := by
  let D := point c.src
  obtain ⟨F,p,e⟩ := testAttained g D
  have a : Effective (D+D) := add_nonneg (pointNonneg _) (pointNonneg _)
  have b : degree D = 1 := pointDegree _
  have r := p.2 _ (largeTest a (by rw [degreeAdd,b]; decide))
  rw [degreeAdd,b] at r
  have z : degree F ≠ 0 := by
    intro l
    obtain ⟨k,m,_⟩ := zeroSection g (pointNonneg c.src)
    have n := p.1.2
    rw [zeroDegree p.1.1 l,sub_zero] at n
    exact n ⟨k,m⟩
  have u : degree F ≠ 1 := by
    intro l
    obtain ⟨x,rfl⟩ := oneEffective p.1.1 l
    obtain ⟨s,hs,rfl⟩ := coverInterval h x
    obtain ⟨k,_,d⟩ := unitChips g h _ hs
    apply p.1.2
    refine ⟨k,?_⟩
    change 0 ≤ point c.src - point (c.run s) + principal k
    rw [sub_add_eq_add_sub,d,sub_self]
  change rank D = 1
  unfold rank
  omega

theorem hZeroOfRank (g : IsMetricGraph X) (D : Divisor X) {n : ℕ}
    (h : rank D + 1 = (n : ℤ)) : h0 D = (n : ℕ∞) := by
  rw [rank,sub_add_cancel] at h
  rw [(evaluationDimension_eq_rank_add_one g D).1,show tau D = n by omega]

theorem classInterpolation (g : IsMetricGraph X) (h : UnitInterval c)
    {a s b : ℝ} (ha : a ∈ c.dom) (hs : s ∈ c.dom) (hb : b ∈ c.dom)
    (l : a < s) (r : s < b) :
    let D := canonical g - point c.src
    pointClass D (c.run s) =
      scalar (s-a) • pointClass D (c.run a) + pointClass D (c.run b) := by
  intro D
  obtain ⟨_,R,e,_,_,_,_,_,L,_,_,_,_,_,val,_⟩ := serreDuality g D
  rw [show canonical g - D = point c.src from sub_sub_cancel _ _] at e
  apply testH1 (D := D)
  intro u
  obtain ⟨f,rfl⟩ := L.surjective u
  have v (x) : L f (pointClass D x) = f.val x := val f x
  rw [map_add,map_smul,v,v,v,smul_eq_mul]
  rcases e.subset f.property with z|⟨k,m,w⟩
  · rw [z]; simp
  simp only [← w,tropicalize,scalarProd,scalarSum]
  exact congrArg scalar (interpolateUnit g h ha hs hb l r k m)

theorem intervalExample :
  ∀ {Z : Type u} [MetricSpace Z] (g : IsMetricGraph Z) (c : Chart Z), UnitInterval c →
    let D := point c.src
    (∀ f : RationalFunction Z, FiniteSection 0 f ↔ ∃ a, ∀ x, f.val x = a) ∧
    (∀ f : RationalFunction Z, FiniteSection (point c.dst - D) f ↔
      ∃ a, ∀ t ∈ c.dom, f.val (c.run t) = a - t) ∧
    (∀ f : RationalFunction Z, FiniteSection D f ∧ f.val c.src = 0 ↔
      ∃ s ∈ c.dom, ∀ t ∈ c.dom, f.val (c.run t) = min t s) ∧
    (∀ s ∈ c.dom, ∃ f : RationalFunction Z,
      (∀ t ∈ c.dom, f.val (c.run t) = min t s) ∧ D + principal f = point (c.run s)) ∧
    rank D = 1 ∧ h0 D = 2 ∧ Subsingleton (H1 (0 : Divisor Z)) ∧
    ∀ a ∈ c.dom, ∀ s ∈ c.dom, ∀ b ∈ c.dom, a < s → s < b →
      (∀ f : RationalFunction Z, FiniteSection D f →
        f.val (c.run s) = min (s - a + f.val (c.run a)) (f.val (c.run b))) ∧
      pointClass (canonical g - D) (c.run s) =
        scalar (s-a) • pointClass (canonical g - D) (c.run a) +
          pointClass (canonical g - D) (c.run b) := by
  intro Z _ g c h D
  have rank1 := unitRank g h
  have a : h0 D = (2 : ℕ∞) := by
    simpa using hZeroOfRank (n := 2) g (point c.src) (by rw [rank1]; decide)
  exact ⟨intervalZero g c h,intervalShift g c h,normalizedUnit g h,unitChips g h,
    rank1,a,intervalH1 g c h,fun _ ha _ hs _ hb l r =>
      ⟨interpolateUnit g h ha hs hb l r,classInterpolation g h ha hs hb l r⟩⟩

theorem markedExample :
  ∃ (c : Chart (Icc (0 : ℝ) 1)) (g : IsMetricGraph (Icc (0 : ℝ) 1)), UnitInterval c ∧
    (∀ t ∈ c.dom, (c.run t).val = t) ∧
    let D := point c.src
    (∀ f : RationalFunction (Icc (0 : ℝ) 1), FiniteSection 0 f ↔ ∃ a, ∀ x, f.val x = a) ∧
    (∀ f : RationalFunction (Icc (0 : ℝ) 1), FiniteSection (point c.dst - D) f ↔
      ∃ a, ∀ t ∈ c.dom, f.val (c.run t) = a - t) ∧
    (∀ f : RationalFunction (Icc (0 : ℝ) 1), FiniteSection D f ∧ f.val c.src = 0 ↔
      ∃ s ∈ c.dom, ∀ t ∈ c.dom, f.val (c.run t) = min t s) ∧
    (∀ s ∈ c.dom, ∃ f : RationalFunction (Icc (0 : ℝ) 1),
      (∀ t ∈ c.dom, f.val (c.run t) = min t s) ∧ D + principal f = point (c.run s)) ∧
    rank D = 1 ∧ h0 D = 2 ∧ Subsingleton (H1 (0 : Divisor (Icc (0 : ℝ) 1))) ∧
    ∀ a ∈ c.dom, ∀ s ∈ c.dom, ∀ b ∈ c.dom, a < s → s < b →
      (∀ f : RationalFunction (Icc (0 : ℝ) 1), FiniteSection D f →
        f.val (c.run s) = min (s - a + f.val (c.run a)) (f.val (c.run b))) ∧
      pointClass (canonical g - D) (c.run s) =
        scalar (s-a) • pointClass (canonical g - D) (c.run a) +
          pointClass (canonical g - D) (c.run b) := by
  obtain ⟨c,g,h,w,_⟩ := intervalInstance
  exact ⟨c,g,h,w,intervalExample g c h⟩

end TropicalRR.After036
