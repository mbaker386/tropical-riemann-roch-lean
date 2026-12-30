module
public import TropicalRR.Phase06.Sides
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {D : Divisor X} {x : X} {c : Chart X}

theorem armNeighborhood (g : IsMetricGraph X) (U : Set X) {a b : Chart X}
    (h : Directions x ![a,b]) (u : ∀ t ∈ Ico 0 a.len, a.run t ∈ U)
    (v : ∀ t ∈ Ico 0 b.len, b.run t ∈ U) : ∃ r > 0, Metric.ball x r ⊆ U := by
  obtain ⟨M,_,w,_⟩ := simpleRefinement g.some {x}
  have m : x ∈ M.verts := w (Finset.mem_singleton_self x)
  obtain ⟨r,p,H⟩ := rays M m
  obtain ⟨f,c⟩ := germIndex m h
  have i : SameGerm a (arm M (f 0)) := c 0
  have j : SameGerm b (arm M (f 1)) := c 1
  obtain ⟨s,sp,sa,_,se⟩ := i
  obtain ⟨t,tp,tb,_,te⟩ := j
  refine ⟨_,lt_min p (lt_min sp tp),?_⟩
  intro y hy
  have q := lt_min_iff.mp (Metric.mem_ball.mp hy)
  obtain ⟨a0,b0⟩ := lt_min_iff.mp q.2
  obtain ⟨k,e⟩ := hitRay H q.1 (y := y) rfl
  obtain ⟨i,rfl⟩ := f.surjective k
  have d : 0 ≤ dist y x := dist_nonneg
  fin_cases i
  · have l : a.run (dist y x) = y := (se _ ⟨d,a0.le⟩).trans e
    exact l ▸ u _ ⟨d,a0.trans_le sa⟩
  have l : b.run (dist y x) = y := (te _ ⟨d,b0.le⟩).trans e
  exact l ▸ v _ ⟨d,b0.trans_le tb⟩

theorem clearOpen (g : IsMetricGraph X) (h : Segment c) (d : ∀ y ∈ c.openArc, ¬Branch y) :
    IsOpen c.openArc := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨s,hs,rfl⟩
  let t : c.interior := ⟨s,hs⟩
  apply armNeighborhood g _ (sides h t (d _ ⟨s,hs,rfl⟩))
  · intro u hu
    change 0 ≤ u ∧ u < c.len-s at hu
    exact ⟨s+u,⟨add_pos_of_pos_of_nonneg hs.1 hu.1,by linarith [hu.2]⟩,rfl⟩
  intro u hu
  change 0 ≤ u ∧ u < s at hu
  exact ⟨s-u,⟨sub_pos.mpr hu.2,(sub_le_self _ hu.1).trans_lt hs.2⟩,rfl⟩

theorem armCompact (h : Segment c) : IsCompact c.closedArc :=
  isCompact_Icc.image_of_continuousOn h.2.1

theorem armPiece (M : Model X) (e : M.Edge) (h : Segment c) (o : IsOpen c.openArc)
    (a : c.src ∈ M.verts) (b : c.dst ∈ M.verts)
    (m : ((M.edge e).openArc ∩ c.openArc).Nonempty) :
    (M.edge e).openArc ⊆ c.openArc ∧ (M.edge e).closedArc ⊆ c.closedArc := by
  have inner : (M.edge e).openArc ⊆ c.openArc := by
    have p : IsPreconnected (M.edge e).openArc :=
      isPreconnected_Ioo.image _ ((chartLip M e).continuousOn.mono Ioo_subset_Icc_self)
    apply IsPreconnected.subset_left_of_subset_union o (armCompact h).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (openInClosed _)) _ m p
    intro y hy
    by_cases v : y ∈ c.closedArc
    · left
      by_contra n
      exact offArc M e hy ((diffEnds v n).elim (fun z => z.symm ▸ a) (fun z => z.symm ▸ b))
    exact .inr v
  refine ⟨inner,?_⟩
  rw [← closureArc M e]
  exact closure_minimal (inner.trans (openInClosed _)) (armCompact h).isClosed

theorem retainedOff {M : Model X} {e : M.Edge} (o : IsOpen c.openArc)
    (n : Disjoint (M.edge e).openArc c.openArc) :
    Disjoint (M.edge e).closedArc c.openArc := by
  rw [← closureArc M e]
  exact disjoint_left.mpr fun _ a b =>
    (closure_minimal (show (M.edge e).openArc ⊆ c.openArcᶜ from
      fun _ u => fun v => disjoint_left.mp n u v) o.isClosed_compl a) b

end TropicalRR.After036
