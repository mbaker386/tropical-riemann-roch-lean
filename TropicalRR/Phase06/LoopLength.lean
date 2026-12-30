module
public import TropicalRR.Phase06.LoopMetric
public import TropicalRR.Proofs.Geometry.Realize
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {l : Chart X} {s : l.interior}

theorem afterLength (u : Segment (l.after s)) (x y : ℝ)
    (m : s.val ≤ x) (n : y ≤ l.len) (r : x ≤ y) :
    eVariationOn l.run (Icc x y) = ENNReal.ofReal (y-x) := by
  let f (t : ℝ) := s.val + t
  have q : Monotone f := fun _ _ b => add_le_add_right b _
  have ct : Continuous f := continuous_const.add continuous_id
  have a : x-s.val ∈ (l.after s).dom :=
    ⟨sub_nonneg.mpr m,sub_le_sub (r.trans n) le_rfl⟩
  have b : y-s.val ∈ (l.after s).dom :=
    ⟨sub_nonneg.mpr (m.trans r),sub_le_sub n le_rfl⟩
  have d : x-s.val ≤ y-s.val := sub_le_sub r le_rfl
  have eq : f '' Icc (x-s.val) (y-s.val) = Icc (f (x-s.val)) (f (y-s.val)) :=
    Subset.antisymm (fun _ ⟨_,w,e⟩ => e ▸ ⟨q w.1,q w.2⟩)
      (intermediate_value_Icc d ct.continuousOn)
  have i := u.2.2 _ a _ b d
  change eVariationOn (l.run ∘ f) _ = _ at i
  rw [eVariationOn.comp_eq_of_monotoneOn _ f (q.monotoneOn _),eq] at i
  simpa [f] using i

theorem rejoinLoop (p : Segment (l.before s)) (q : Segment (l.after s)) :
    ContinuousOn l.run l.dom ∧ ∀ x ∈ l.dom, ∀ y ∈ l.dom, x ≤ y →
      eVariationOn l.run (Icc x y) = ENNReal.ofReal (y-x) := by
  have b (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ s.val) (r : x ≤ y) :
      eVariationOn l.run (Icc x y) = ENNReal.ofReal (y-x) :=
    p.2.2 x ⟨hx,r.trans hy⟩ y ⟨hx.trans r,hy⟩ r
  have v (x) (hx : x ∈ l.dom) (y) (hy : y ∈ l.dom) (r : x ≤ y) :
      eVariationOn l.run (Icc x y) = ENNReal.ofReal (y-x) := by
    rcases le_total y s.val with u|u
    · exact b x y hx.1 u r
    rcases le_total s.val x with w|w
    · exact afterLength q x y w hy.2 r
    rw [← varSplit _ w u,b _ _ hx.1 le_rfl w,afterLength q _ _ le_rfl hy.2 u,
      ← ENNReal.ofReal_add (sub_nonneg.mpr w) (sub_nonneg.mpr u)]
    congr 1
    linarith
  refine ⟨?_,v⟩
  have up (x) (hx : x ∈ l.dom) (y) (hy : y ∈ l.dom) (r : x ≤ y) :
      dist (l.run x) (l.run y) ≤ |x-y| := by
    have e := eVariationOn.edist_le l.run (left_mem_Icc.mpr r) (right_mem_Icc.mpr r)
    rw [edist_dist,v x hx y hy r] at e
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr r)]
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr r)).mp e
  suffices LipschitzOnWith 1 l.run l.dom from this.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total x y with k|k
  · exact up _ hx _ hy k
  rw [dist_comm,abs_sub_comm]
  exact up _ hy _ hx k

theorem installTail {Y : Type v} {a l : Chart Y} (h : TailShape a l) (v : a.len = 1) :
    ∃ _m : MetricSpace Y, IsMetricGraph Y ∧ TailAndCircle a l := by
  let s : l.interior := ⟨_,midInt l⟩
  let C := loopCells h s
  let _ := chainMetric C
  let M : Model Y := ⟨C,installed C⟩
  have b : Segment (l.before s) := edgeSegment M (1 : Fin 3)
  have d : Segment (l.after s) := edgeSegment M (2 : Fin 3)
  obtain ⟨u,r⟩ := rejoinLoop b d
  exact ⟨chainMetric C,⟨M⟩,edgeSegment M (0 : Fin 3),v,h.2.1,h.2.2.1,u,h.2.2.2.1,r,h.2.2.2.2⟩

end TropicalRR.After036
