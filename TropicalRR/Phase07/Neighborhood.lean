module
public import TropicalRR.Phase07.Kernel
public import TropicalRR.Phase06.Realization

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo After026 After036
variable [MetricSpace X] {D : Divisor X}

theorem regionNhds (g : IsMetricGraph X) (S : Star D) : S.region ∈ nhds S.center := by
  obtain ⟨M,_,_,v,e,h⟩ := realizeStar g S
  obtain ⟨r,p,q⟩ := rays M v
  apply Metric.mem_nhds_iff.mpr
  refine ⟨r,p,?_⟩
  intro y hy
  obtain ⟨j,t,ht,rfl⟩ := (q.2.1 y).mp hy
  obtain ⟨i,rfl⟩ := e.surjective j
  have a : (S.arm i).Agrees (arm M (e i)) := h i
  have l : t ∈ (S.arm i).dom := ⟨ht.1,le_trans ht.2.le <|
    le_trans (show r ≤ 2*r by rw [two_mul]; exact le_add_of_nonneg_right p.le)
      ((q.1 _).le.trans_eq a.1.symm)⟩
  exact ⟨i,t,l,a.2 t l⟩

theorem centralStar (g : IsMetricGraph X) (D : Divisor X) (x : X) :
    ∃ S : Star D, S.center = x ∧ x ∈ interior S.region := by
  obtain ⟨M,a,b,_⟩ := simpleRefinement g.some (insert x D.support)
  have d : Supports M D := fun _ k => b (Finset.mem_insert_of_mem k)
  obtain ⟨S,z,_⟩ := exactStar a d (b (Finset.mem_insert_self _ _))
  exact ⟨S,z,mem_interior_iff_mem_nhds.mpr (z ▸ regionNhds g S)⟩

theorem pairSeparated (S : Star D) : IsSeparated S.pairModule := by
  intro p q e
  apply Subtype.ext
  apply Prod.ext
  · funext x
    let f : Dual S.pairModule := (LinearMap.proj x).comp
      ((LinearMap.fst T (S.region → T) T).comp S.pairModule.subtype)
    exact LinearMap.congr_fun e f
  exact LinearMap.congr_fun e S.rho

theorem generatorsSeparated (Y : Type u) : IsSeparated (Free Y) := by
  intro p q e
  ext y
  exact LinearMap.congr_fun e (Finsupp.lapply y)

theorem starNeighborhoods :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    (∀ S : Star D, S.region ∈ nhds S.center) ∧
    (∀ x : X, ∃ S : Star D, S.center = x ∧ x ∈ interior S.region) ∧
    (∀ S : Star D, IsSeparated S.pairModule) ∧ IsSeparated (Free X) := by
  intro Y _ g E
  exact ⟨regionNhds g,centralStar g E,pairSeparated,generatorsSeparated Y⟩

theorem restrictSection (g : IsMetricGraph X) (s : X → T) (w : s ∈ H0 D)
    (S : Star D) : S.restrict s ∈ S.regular := by
  rcases w with rfl|⟨f,u,rfl⟩
  · exact .inl rfl
  obtain ⟨M,_,d,_,a⟩ := replacementModel S g
  obtain ⟨m,l,r⟩ := principalDirs f S.center S.directions
  refine .inr ⟨f.val,m,?_,?_,rfl⟩
  · intro i
    refine ⟨l i,?_⟩
    obtain ⟨e,he⟩ := a i
    rw [← he]
    exact ⟨((rationalOnAnyModel M f.val).mp f.property).2 e,
      (onOpenEdge D M e (openDisjoint M d e) f).mp (fun x _ => u x)⟩
  have k : 0 ≤ (D + principal f) S.center := u _
  rw [Finsupp.add_apply,r] at k
  omega

end TropicalRR.After044
