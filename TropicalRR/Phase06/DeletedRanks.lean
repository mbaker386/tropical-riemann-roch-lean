module
public import TropicalRR.Phase06.Delete
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo Filter
open scoped Topology UniformConvergence
variable [MetricSpace X] {c : Chart X}

theorem finiteNotClosed (g : IsMetricGraph X) (h : UnitInterval c) :
    ¬ IsClosed (finitePart (nonconstantModule g h)) := by
  intro closed
  obtain ⟨z,_,b,i⟩ := inverseCoord h
  let F (t : ℝ) := UniformFun.ofFun (fun x => min (z x) t)
  have conv : Tendsto F (𝓝[>] 0) (𝓝 (constU X 0)) := by
    apply UniformFun.tendsto_iff_tendstoUniformly.mpr
    rw [Metric.tendstoUniformly_iff]
    intro ε p
    apply mem_of_superset (Ioo_mem_nhdsGT p)
    intro t ht x
    change dist (0 : ℝ) (min (z x) t) < ε
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (le_min (b x).1.1 ht.1.le)]
    exact (min_le_right _ _).trans_lt ht.2
  have m : constU X 0 ∈ finitePart (nonconstantModule g h) := by
    apply closed.mem_of_tendsto conv
    apply mem_of_superset (Ioc_mem_nhdsGT c.pos)
    intro t ht
    obtain ⟨f,_,u,_,e⟩ := positiveUnit g h ⟨ht.1.le,ht.2⟩ ht.1 0
    have q : (fun x => min (z x) t) = f.val := by
      funext x
      obtain ⟨s,a,rfl⟩ := coverInterval h x
      rw [i _ a,e _ a,add_zero]
    change tropicalize (fun x => min (z x) t) ∈ nonconstantModule g h
    rwa [q]
  change kept (point c.src) (tropicalize (fun _ => 0)) at m
  exact m.2 ⟨0,fun _ => rfl⟩

theorem selfTest (g : IsMetricGraph X) (h : UnitInterval c)
    (D : Divisor X) (p : Effective D) : subTest D D (nonconstantModule g h) := by
  refine ⟨p,?_⟩
  rintro ⟨f,_,m,l⟩
  have b : 0 ≤ principal f := by
    have a := sub_nonneg.mpr l
    rwa [add_sub_cancel_left] at a
  obtain ⟨r,e⟩ := (constantIff f).mp (zeroDegree b (principalDegree f))
  exact m.2 ⟨r,fun x => congrArg scalar (e x)⟩

theorem deletedBaker (g : IsMetricGraph X) (h : UnitInterval c) :
    let D := point c.src
    let M := nonconstantModule g h
    bnPlusOne D M = 1 ∧ bnPlusOne (D+D) M = 2 := by
  intro D M
  have a : Effective D := pointNonneg _
  have sub : (M : Set (X → T)) ⊆ H0 D := fun _ m => m.1
  have n : M ≠ ⊥ := by
    obtain ⟨f,_,m,_⟩ := positiveUnit g h (lenDom _) c.pos 0
    exact (Submodule.ne_bot_iff _).mpr ⟨_,m,fun e => scalarNe _ (congrFun e c.src)⟩
  have subTwo : (M : Set (X → T)) ⊆ H0 (D+D) := by
    intro u m
    rcases sub m with z|⟨k,p,e⟩
    · exact .inl z
    exact .inr ⟨k,sectionMono (le_add_of_nonneg_right a) _ p,e⟩
  obtain ⟨i,_,ip,iEq,_,_,lo,_⟩ := degreeCriterion g D M sub n
  obtain ⟨j,_,_,jEq,_,_,hi,bound⟩ := degreeCriterion g _ M subTwo n
  have de : degree D = 1 := pointDegree _
  have il := lo _ (selfTest g h D a)
  have jl := hi _ (selfTest g h (D+D) (add_nonneg a a))
  rw [degreeAdd] at jl
  have ju : ((1 : ℕ) : ℕ∞) < bnPlusOne (D+D) M := by
    apply (bound 1).mpr
    intro B eff one
    obtain ⟨x,rfl⟩ := oneEffective eff one
    obtain ⟨s,hs,rfl⟩ := coverInterval h x
    rcases hs.1.eq_or_lt with e|e
    · subst s
      obtain ⟨k,p,m,q,_⟩ := positiveUnit g h (lenDom _) c.pos 0
      refine ⟨k,sectionMono (le_add_of_nonneg_right a) _ p,m,?_⟩
      rw [add_assoc]
      exact le_add_of_nonneg_right p
    obtain ⟨k,p,m,q,_⟩ := positiveUnit g h hs e 0
    refine ⟨k,sectionMono (le_add_of_nonneg_right a) _ p,m,?_⟩
    rw [add_assoc,show D + principal k = _ from q]
    exact le_add_of_nonneg_left a
  rw [jEq,Nat.cast_lt] at ju
  rw [iEq,jEq,show i = 1 by omega,show j = 2 by omega]
  simp

theorem deletedConstants :
  ∀ {Z : Type u} [MetricSpace Z], IsMetricGraph Z → ∀ c : Chart Z, UnitInterval c →
    let D := point c.src
    ∃ M : Submodule T (Z → T),
      (∀ f, f ∈ M ↔ f ∈ H0 D ∧ ¬ ∃ r : ℝ, ∀ x, f x = scalar r) ∧
      ¬ IsClosed (finitePart M) ∧ bnPlusOne D M = 1 ∧ bnPlusOne (D+D) M = 2 ∧
        evaluationDimension (M : Set (Z → T)) = 2 := by
  intro Z _ g c h D
  obtain ⟨l,r⟩ := deletedBaker g h
  exact ⟨nonconstantModule g h,fun _ => Iff.rfl,finiteNotClosed g h,l,r,
    pointSampleDimension g h (fun _ a => a.1) (containsPositive g h)⟩

end TropicalRR.After036
