module
public import TropicalRR.Phase05.Parameter
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo

theorem coordinateExists :
  ∀ {Z : Type u} [MetricSpace Z], IsMetricGraph Z → ∀ c : Chart Z, UnitInterval c →
    ∃ f : RationalFunction Z, (∀ t ∈ c.dom, f.val (c.run t) = t) ∧
      principal f = point c.dst - point c.src := by
  intro Z _ g c h
  obtain ⟨z,_,_,inv⟩ := inverseCoord h
  obtain ⟨⟨_,path⟩,eq⟩ := oneModel h.1.1 h.2.2 (chartDist g h)
  change _ = oneEdge c _ _ at eq
  subst_vars
  let M : Model Z := ⟨oneEdge c h.1.1 h.2.2,path⟩
  have A : AffineOnModel M z (fun _ => 1) := by
    intro e t ht
    change z (c.run t) = z (c.run 0) + ((1:ℤ):ℝ) * t
    rw [inv t ht,inv 0 (zeroDom _),Int.cast_one,one_mul,zero_add]
  let f : RationalFunction Z := ⟨z,M,_,A⟩
  refine ⟨f,inv,?_⟩
  rw [principalEq f A]
  change (∑ _ : Fin 1, contribution c.src c.dst 1) = _
  simp [contribution,point]

theorem zeroFinite [MetricSpace X] (f : RationalFunction X) :
    FiniteSection 0 f ↔ ∃ a, ∀ x, f.val x = a := by
  rw [← constantIff,FiniteSection,zero_add]
  exact ⟨fun h => zeroDegree h (principalDegree f),fun e => e.symm ▸ (le_refl 0 : Effective (0 : Divisor X))⟩

theorem intervalZero :
  ∀ {Z : Type u} [MetricSpace Z] (_g : IsMetricGraph Z) (c : Chart Z), UnitInterval c →
    let _D := point c.src
    (∀ f : RationalFunction Z, FiniteSection 0 f ↔ ∃ a, ∀ x, f.val x = a) := by
  intro Z _ _ _ _
  exact zeroFinite

theorem intervalShift :
  ∀ {Z : Type u} [MetricSpace Z] (_g : IsMetricGraph Z) (c : Chart Z), UnitInterval c →
    let D := point c.src
    (∀ f : RationalFunction Z, FiniteSection (point c.dst - D) f ↔
      ∃ a, ∀ t ∈ c.dom, f.val (c.run t) = a - t) := by
  intro Z _ g c h
  obtain ⟨z,inv,d⟩ := coordinateExists g c h
  intro D f
  obtain ⟨u,v,p⟩ := rationalAdd z f
  change FiniteSection (point c.dst - point c.src) f ↔ _
  rw [← d,show FiniteSection (principal z) f ↔ FiniteSection 0 u by
    rw [FiniteSection,FiniteSection,p,zero_add],zeroFinite]
  constructor
  · rintro ⟨a,w⟩
    refine ⟨a,fun t ht => ?_⟩
    have r := w (c.run t)
    rw [v,Pi.add_apply,inv t ht] at r
    linarith
  rintro ⟨a,w⟩
  refine ⟨a,fun x => ?_⟩
  obtain ⟨t,ht,rfl⟩ := show x ∈ c.closedArc by rw [h.2.2]; trivial
  rw [v,Pi.add_apply,inv t ht,w t ht,add_sub_cancel]

theorem normalizationContrast :
  ∀ {Z : Type u} [MetricSpace Z], IsMetricGraph Z → ∀ c : Chart Z, UnitInterval c →
    (∀ f : RationalFunction Z, FiniteSection 0 f → ∀ x, f.val x = 0 → ∀ y, f.val y = 0) ∧
    (∀ x, ∃ f : RationalFunction Z, FiniteSection (point c.dst - point c.src) f ∧
      f.val x = 0 ∧ ∀ y, y ≠ x → f.val y ≠ 0) ∧
    (∀ f : RationalFunction Z, FiniteSection (point c.dst - point c.src) f →
      ∀ x y, f.val x = 0 → f.val y = 0 → x = y) := by
  intro Z _ g c h
  have onto (x : Z) : ∃ t ∈ c.dom, c.run t = x :=
    show x ∈ c.closedArc by rw [h.2.2]; trivial
  have unique (f : RationalFunction Z) (hf : FiniteSection (point c.dst - point c.src) f)
      (x y : Z) (a : f.val x = 0) (b : f.val y = 0) : x = y := by
    obtain ⟨k,w⟩ := (intervalShift g c h f).mp hf
    obtain ⟨s,hs,rfl⟩ := onto x
    obtain ⟨t,ht,rfl⟩ := onto y
    rw [w s hs] at a
    rw [w t ht] at b
    exact congrArg c.run (by linarith : s = t)
  refine ⟨?_,?_,unique⟩
  · intro f hf x hx y
    obtain ⟨a,p⟩ := (intervalZero g c h f).mp hf
    exact (p y).trans ((p x).symm.trans hx)
  intro x
  obtain ⟨s,hs,rfl⟩ := onto x
  obtain ⟨z,v,_⟩ := coordinateExists g c h
  obtain ⟨k,a,_⟩ := rationalConst g s
  obtain ⟨n,e,_⟩ := rationalNeg z
  obtain ⟨f,w,_⟩ := rationalAdd k n
  have val (t : ℝ) (ht : t ∈ c.dom) : f.val (c.run t) = s-t := by
    rw [w,e,Pi.add_apply,Pi.neg_apply,a,v t ht,sub_eq_add_neg]
  have hf := (intervalShift g c h f).mpr ⟨s,val⟩
  have hx := (val s hs).trans (sub_self _)
  exact ⟨f,hf,hx,fun y ne hy => ne (unique f hf y _ hy hx)⟩

theorem intervalInstance :
  ∃ c : Chart (Icc (0 : ℝ) 1), IsMetricGraph (Icc (0 : ℝ) 1) ∧ UnitInterval c ∧
    (∀ t ∈ c.dom, (c.run t).val = t) ∧
    (∀ f : RationalFunction (Icc (0 : ℝ) 1), FiniteSection 0 f ↔ ∃ a, ∀ x, f.val x = a) ∧
    (∀ f : RationalFunction (Icc (0 : ℝ) 1), FiniteSection (point c.dst - point c.src) f ↔
      ∃ a, ∀ t ∈ c.dom, f.val (c.run t) = a - t) := by
  let c : Chart (Icc (0:ℝ) 1) := ⟨1,zero_lt_one,fun t =>
    if h : t ∈ Icc (0:ℝ) 1 then ⟨t,h⟩ else ⟨0,left_mem_Icc.mpr zero_le_one⟩⟩
  have eq (t) (ht : t ∈ c.dom) : (c.run t).val = t := by
    change t ∈ Icc (0:ℝ) 1 at ht
    simp [c,ht]
  have inj : InjOn c.run c.dom := fun s hs t ht e =>
    (eq s hs).symm.trans ((congrArg Subtype.val e).trans (eq t ht))
  have cov : c.closedArc = univ :=
    eq_univ_of_forall (fun x => ⟨x.val,x.property,Subtype.ext (eq x.val x.property)⟩)
  have distEq (s) (hs : s ∈ c.dom) (t) (ht : t ∈ c.dom) :
      dist (c.run s) (c.run t) = |s-t| := by
    rw [Subtype.dist_eq,Real.dist_eq,eq s hs,eq t ht]
  obtain ⟨⟨_,path⟩,w⟩ := oneModel inj cov distEq
  change _ = oneEdge c _ _ at w
  subst_vars
  let M : Model (Icc (0:ℝ) 1) := ⟨oneEdge c inj cov,path⟩
  have h : UnitInterval c := ⟨edgeSegment M ⟨0,M.nonempty⟩,rfl,cov⟩
  exact ⟨c,⟨M⟩,h,eq,intervalZero ⟨M⟩ c h,intervalShift ⟨M⟩ c h⟩

end TropicalRR.After026
