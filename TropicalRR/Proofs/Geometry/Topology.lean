module
public import TropicalRR.Proofs.Geometry.Components
public import TropicalRR.Proofs.Geometry.Paths
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable [MetricSpace X] (M : Model X)

include M

theorem compactModel : CompactSpace X := by
  have eq : (univ : Set X) = ⋃ e, (M.edge e).closedArc :=
    Set.eq_univ_of_forall (fun x => mem_iUnion.mpr (arcCover M.toCells x)) |>.symm
  exact ⟨eq ▸ isCompact_iUnion (compactArc M)⟩

theorem connectedModel : ConnectedSpace X := by
  rw [connectedSpace_iff_univ]
  refine ⟨⟨(M.edge ⟨0,M.nonempty⟩).src,mem_univ _⟩,isPreconnected_of_forall_pair ?_⟩
  intro x _ y _
  obtain ⟨l,h⟩ := linked M.toCells x y
  obtain ⟨p,c,hx,hy,_⟩ := drawChain M h (show (0:ℝ) < 1 from zero_lt_one)
  exact ⟨p '' Icc 0 1,subset_univ _,⟨_,left_mem_Icc.mpr zero_le_one,hx⟩,⟨_,right_mem_Icc.mpr zero_le_one,hy⟩,
    isPreconnected_Icc.image p c⟩

theorem withinBall (x : X) (r : ℝ) (y : X) (hy : y ∈ Metric.ball x r) :
    ∃ U ⊆ Metric.ball x r, x ∈ U ∧ y ∈ U ∧ IsPreconnected U := by
  have short : ∃ l ∈ M.costs x y, l < r := by
    by_contra! no
    have h := (M.pathMetric x y).2.2 (show r ∈ lowerBounds _ from fun a ha => no a ha)
    rw [dist_comm] at h
    exact (Metric.mem_ball.mp hy).not_ge h
  obtain ⟨l,hl,lt⟩ := short
  obtain ⟨p,c,hx,hy',len⟩ := drawChain M hl (show (0:ℝ) < 1 from zero_lt_one)
  refine ⟨p '' Icc 0 1,?_,⟨_,left_mem_Icc.mpr zero_le_one,hx⟩,⟨_,right_mem_Icc.mpr zero_le_one,hy'⟩,
    isPreconnected_Icc.image p c⟩
  rintro _ ⟨s,hs,rfl⟩
  have h := eVariationOn.edist_le p hs (left_mem_Icc.mpr zero_le_one)
  rw [len,hx,edist_dist] at h
  exact Metric.mem_ball.mpr ((ENNReal.ofReal_le_ofReal_iff (chainNonneg hl)).mp h |>.trans_lt lt)

theorem localModel : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball x r,Metric.ball_mem_nhds _ hr,isPreconnected_of_forall_pair ?_,sub⟩
  intro y hy z hz
  obtain ⟨A,a,ax,ay,c⟩ := withinBall M x r y hy
  obtain ⟨B,b,bx,bz,d⟩ := withinBall M x r z hz
  exact ⟨_,union_subset a b,.inl ay,.inr bz,c.union x ax bx d⟩

theorem noIsolated (x : X) : ¬ IsOpen ({x} : Set X) := by
  intro hx
  let e : M.Edge := ⟨0,M.nonempty⟩
  have other : ∃ y, y ≠ x := by
    by_cases h : (M.edge e).src = x
    · exact ⟨_,fun k => endsNe M.toCells e (h.trans k.symm)⟩
    exact ⟨_,h⟩
  obtain ⟨y,hy⟩ := other
  have pre := (connectedSpace_iff_univ.mp (connectedModel M)).isPreconnected
  obtain ⟨z,_,a,b⟩ := pre _ _ hx isClosed_singleton.isOpen_compl
    (by rw [union_compl_self]) ⟨x,mem_univ _,rfl⟩ ⟨y,mem_univ _,hy⟩
  exact b a

theorem chartTopology (U : Set X) : IsOpen U ↔ ∀ e, IsOpen ((M.edge e).param ⁻¹' U) := by
  have cont (e : M.Edge) : Continuous (M.edge e).param :=
    continuousOn_iff_continuous_domRestrict.mp (chartLip M e).continuousOn
  constructor
  · exact fun h e => h.preimage (cont e)
  intro h
  let K (e : M.Edge) := (M.edge e).param '' ((M.edge e).param ⁻¹' U)ᶜ
  have compact (e : M.Edge) : IsCompact (K e) := by
    let _ : CompactSpace (M.edge e).dom := isCompact_iff_compactSpace.mp isCompact_Icc
    exact (h e).isClosed_compl.isCompact.image (cont e)
  have eq : Uᶜ = ⋃ e, K e := by
    ext x
    constructor
    · intro hx
      obtain ⟨e,s,hs,rfl⟩ := arcCover M.toCells x
      exact mem_iUnion.mpr ⟨e,⟨s,hs⟩,hx,rfl⟩
    intro hx
    obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp hx
    exact ht
  rw [← isClosed_compl_iff,eq]
  exact (isCompact_iUnion compact).isClosed

end Geo
open Geo

theorem topology :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
    CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X ∧
    (∀ x : X, ¬ IsOpen ({x} : Set X)) ∧
    (∀ M : Model X, ∀ U : Set X, IsOpen U ↔
      ∀ e, IsOpen ((M.edge e).param ⁻¹' U)) := by
  rintro X _ ⟨M⟩
  exact ⟨compactModel M,connectedModel M,localModel M,noIsolated M,chartTopology⟩

end TropicalRR
