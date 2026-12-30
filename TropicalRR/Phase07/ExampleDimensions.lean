module
public import TropicalRR.Phase07.TailCanonical

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo After026 After036
variable [MetricSpace X] {a l : Chart X}

theorem dimensionOne (g : IsMetricGraph X) (x : X) {D : Divisor X} (h : degree D = 0)
    (w : ∃ f : RationalFunction X, FiniteSection D f) : h0 D = 1 := by
  obtain ⟨E,p,e⟩ := testAttained g D
  have hi := p.2 (point x) (largeTest (pointNonneg x) (by rw [h,pointDegree]; decide))
  rw [pointDegree] at hi
  have lo := degreeNonneg p.1.1
  have nz : degree E ≠ 0 := by
    intro z
    have q := p.1.2
    rw [zeroDegree p.1.1 z,sub_zero] at q
    exact q w
  simpa using hZeroOfRank g D (n := 1) (by unfold rank; omega)

theorem constantsDimension (g : IsMetricGraph X) (x : X) :
    h0 (0 : Divisor X) = 1 := by
  obtain ⟨f,h,_⟩ := zeroSection g (le_refl 0)
  exact dimensionOne g x (map_zero Finsupp.degree) ⟨f,h⟩

theorem vanishesDual (g : IsMetricGraph X) (D : Divisor X)
    (l : degree (canonical g) < degree D) : h1 D = 0 := by
  rw [(serreDuality g D).1]
  apply emptyDimension
  rintro ⟨f,h⟩
  have k := degreeNonneg h
  rw [degreeAdd,principalDegree,degreeSub] at k
  omega

theorem intervalDimensions (g : IsMetricGraph X) (h : UnitInterval a) :
    h0 (0 : Divisor X) = 1 ∧ h1 (0 : Divisor X) = 0 ∧
    h0 (point a.src) = 2 ∧ h1 (point a.src) = 0 := by
  have d := intervalDegree g h
  refine ⟨constantsDimension g a.src,vanishesDual g _ ?_,?_,vanishesDual g _ ?_⟩
  · rw [d,show degree (0 : Divisor X) = 0 from map_zero Finsupp.degree]
    decide
  · simpa using hZeroOfRank g (point a.src) (n := 2) (by rw [unitRank g h]; decide)
  rw [d,pointDegree]
  decide

theorem tailDimensions (g : IsMetricGraph X) (h : TailAndCircle a l) :
    h0 (0 : Divisor X) = 1 ∧ h1 (0 : Divisor X) = 1 ∧
    h0 (point a.src) = 1 ∧ h1 (point a.src) = 0 ∧
    ∃ f : RationalFunction X, (∀ t ∈ a.dom, f.val (a.run t) = t) ∧
      (∀ x ∈ l.closedArc, f.val x = 1) ∧
      canonical g = point a.dst - point a.src ∧ point a.dst - point a.src = principal f := by
  obtain ⟨f,_,v,w,k⟩ := tailCoordinate g h
  have e := tailCanonical g h
  have d : degree (canonical g) = 0 := by rw [e,degreeSub,pointDegree,pointDegree,sub_self]
  refine ⟨constantsDimension g a.src,?_,tailDimension g h,vanishesDual g _ ?_,
    f,v,fun x hx => (w x hx).trans h.2.1,e,k.symm⟩
  · rw [(serreDuality g 0).1,sub_zero]
    obtain ⟨z,_,q⟩ := rationalNeg f
    apply dimensionOne g a.src d
    exact ⟨z,by rw [FiniteSection,q,k,e,add_neg_cancel]; exact le_refl _⟩
  rw [d,pointDegree]
  decide

end TropicalRR.After044
