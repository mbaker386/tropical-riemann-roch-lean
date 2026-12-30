module
public import TropicalRR.Phase06.LoopCeil
public import TropicalRR.Phase06.IntervalExample
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {a l : Chart X} {f : RationalFunction X}

theorem integralJunction {A b s t : ℝ} (u : 0 < s) (v : 0 < t)
    (p : ⌈A⌉ ≤ (1 : ℤ)) (q : ⌈-A⌉ + ⌈b/s⌉ + ⌈-(-b/t)⌉ ≤ (0 : ℤ))
    (r : 0 ≤ (0 : ℤ) - (⌈-(b/s)⌉ + ⌈-b/t⌉)) : b = 0 := by
  have pos (x : ℝ) (k : 0 < x) : (0 : ℤ) < ⌈x⌉ :=
    Int.cast_pos.mp (k.trans_le (Int.le_ceil x))
  rcases lt_trichotomy b 0 with k|k|k
  · have i := pos _ (neg_pos.mpr (div_neg_of_neg_of_pos k u))
    have j := pos _ (div_pos (neg_pos.mpr k) v)
    omega
  · exact k
  have i := pos _ (div_pos k u)
  have j := pos _ (neg_pos.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos k) v))
  have z : (0 : ℤ) ≤ ⌈A⌉ + ⌈-A⌉ := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_zero,Int.cast_add]
    linarith [Int.le_ceil A,Int.le_ceil (-A)]
  omega

theorem circleCut (g : IsMetricGraph X) (h : TailAndCircle a l) (s : l.interior)
    (m : FiniteSection (point a.src) f) :
    f.val (l.run s.val) = f.val a.dst ∧ (point a.src + principal f) (l.run s.val) = 0 := by
  obtain ⟨p,q,r⟩ := tailInequalities g h s m
  have d : 0 ≤ (point a.src + principal f) (l.run s.val) := m _
  rw [← neg_sub (f.val (l.run s.val)) (f.val a.dst)] at q r
  have e := integralJunction s.property.1 (sub_pos.mpr s.property.2) p q (d.trans r)
  refine ⟨sub_eq_zero.mp e,le_antisymm ?_ d⟩
  simpa only [e,neg_zero,zero_div,Int.ceil_zero,add_zero,sub_zero] using r

theorem constantOnCircle (g : IsMetricGraph X) (h : TailAndCircle a l)
    (b : FiniteSection (point a.src) f) : ∀ x ∈ l.closedArc, f.val x = f.val a.dst := by
  rintro _ ⟨t,ht,rfl⟩
  rcases splitDom ht with rfl|rfl|p
  · exact congrArg f.val h.2.2.1
  · exact congrArg f.val h.2.2.2.1
  exact (circleCut g h ⟨t,p⟩ b).1

theorem circleMiss (g : IsMetricGraph X) (h : TailAndCircle a l) {x : X} (w : x ∈ l.openArc) :
    Test (point a.src) (point x) := by
  obtain ⟨s,k,rfl⟩ := w
  refine ⟨pointNonneg _,?_⟩
  rintro ⟨f,p⟩
  have d : point (l.run s) ≤ point a.src + principal f := by
    rw [← sub_nonneg,← sub_add_eq_add_sub]
    exact p
  have m : FiniteSection (point a.src) f := (pointNonneg _).trans d
  have v := d (l.run s)
  have e : (point a.src + principal f) (l.run s) = 0 := (circleCut g h ⟨s,k⟩ m).2
  rw [e] at v
  simp [point] at v

theorem tailRank (g : IsMetricGraph X) (h : TailAndCircle a l) : rank (point a.src) = 0 := by
  obtain ⟨F,p,e⟩ := testAttained g (point a.src)
  have r := p.2 _ (circleMiss g h ⟨_,midInt l,rfl⟩)
  rw [pointDegree] at r
  have z : degree F ≠ 0 := by
    intro l
    obtain ⟨k,m,_⟩ := zeroSection g (pointNonneg a.src)
    have n := p.1.2
    rw [zeroDegree p.1.1 l,sub_zero] at n
    exact n ⟨k,m⟩
  unfold rank
  omega

end TropicalRR.After036
