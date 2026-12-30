module
public import TropicalRR.Phase05.OneEdge
public import TropicalRR.Next.Rank
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {c : Chart X}

theorem chartDist (g : IsMetricGraph X) (h : UnitInterval c) :
    ∀ s ∈ c.dom, ∀ t ∈ c.dom, dist (c.run s) (c.run t) = |s-t| := by
  obtain ⟨z,ct,w,inv⟩ := inverseCoord h
  obtain ⟨M⟩ := g
  have test : M.EdgeLip z := by
    rw [edgeIff]
    intro e a ha b hb
    let d := M.edge e
    let p := z ∘ d.run
    have hs := edgeSegment M e
    have cont : ContinuousOn p d.dom := ct.comp_continuousOn hs.2.1
    have eq : EqOn (c.run ∘ p) d.run d.dom := fun _ _ => (w _).2
    have inj : InjOn p d.dom := by
      intro i hi j hj ij
      exact hs.1 hi hj ((eq hi).symm.trans ((congrArg c.run ij).trans (eq hj)))
    have each (i : ℝ) (hi : i ∈ d.dom) (j : ℝ) (hj : j ∈ d.dom) (ij : i ≤ j) :
        |p i - p j| ≤ |i-j| := by
      have sub : Icc i j ⊆ d.dom := Icc_subset_Icc hi.1 hj.2
      have v := hs.2.2 i hi j hj ij
      rw [← eVariationOn.congr (eq.mono sub)] at v
      rw [abs_sub_comm i,abs_of_nonneg (sub_nonneg.mpr ij)]
      apply (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ij)).mp
      rcases cont.strictMonoOn_of_injOn_Icc' d.pos.le inj with m|m
      · have L := m.monotoneOn.mono sub
        rw [eVariationOn.comp_eq_of_monotoneOn c.run p L,
            (cont.mono sub).image_Icc_of_monotoneOn ij L,
            h.1.2.2 (p i) (w _).1 (p j) (w _).1 (m.monotoneOn hi hj ij)] at v
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (m.monotoneOn hi hj ij)),v]
      have L := m.antitoneOn.mono sub
      have im : p '' Icc i j = Icc (p j) (p i) :=
        Subset.antisymm (by
          rintro _ ⟨k,hk,rfl⟩
          exact ⟨m.antitoneOn (sub hk) hj hk.2,m.antitoneOn hi (sub hk) hk.1⟩)
          (intermediate_value_Icc' ij (cont.mono sub))
      rw [eVariationOn.comp_eq_of_antitoneOn c.run p L,im,
          h.1.2.2 (p j) (w _).1 (p i) (w _).1 (m.antitoneOn hi hj ij)] at v
      rw [abs_of_nonneg (sub_nonneg.mpr (m.antitoneOn hi hj ij)),v]
    rcases le_total a b with l|l
    · exact each a ha b hb l
    rw [abs_sub_comm,abs_sub_comm a]
    exact each b hb a ha l
  intro s hs t ht
  have lo := lipIff.mp ((modelTest M z).mpr test) (c.run s) (c.run t)
  rw [inv s hs,inv t ht] at lo
  refine le_antisymm ?_ lo
  have up (a) (ha : a ∈ c.dom) (b) (hb : b ∈ c.dom) (ab : a ≤ b) :
      dist (c.run a) (c.run b) ≤ |a-b| := by
    have v := eVariationOn.edist_le c.run (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab)
    rw [edist_dist,h.1.2.2 a ha b hb ab] at v
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ab)]
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ab)).mp v
  rcases le_total s t with l|l
  · exact up s hs t ht l
  rw [dist_comm,abs_sub_comm]
  exact up t ht s hs l

end TropicalRR.After026
