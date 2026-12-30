module
public import TropicalRR.Phase06.OpenArm
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {c d : Chart X}

theorem segmentBound (h : Segment c) {s t : ℝ} (hs : s ∈ c.dom) (ht : t ∈ c.dom) :
    dist (c.run s) (c.run t) ≤ |s-t| := by
  have up (a) (ha : a ∈ c.dom) (b) (hb : b ∈ c.dom) (ab : a ≤ b) :
      dist (c.run a) (c.run b) ≤ |a-b| := by
    have v := eVariationOn.edist_le c.run (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab)
    rw [edist_dist,h.2.2 a ha b hb ab] at v
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ab)]
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ab)).mp v
  rcases le_total s t with l|l
  · exact up s hs t ht l
  rw [dist_comm,abs_sub_comm]
  exact up t ht s hs l

theorem onSubarc (h : Segment c) (hs : Segment d) (m : d.closedArc ⊆ c.closedArc)
    (f : X → ℝ) (u : ∀ a ∈ c.dom, ∀ b ∈ c.dom, |f (c.run a) - f (c.run b)| ≤ |a-b|) :
    ∀ a ∈ d.dom, ∀ b ∈ d.dom, |f (d.run a) - f (d.run b)| ≤ |a-b| := by
  have inv : ∀ x : X, ∃ t, x ∈ c.closedArc → t ∈ c.dom ∧ c.run t = x := by
    intro x
    by_cases k : x ∈ c.closedArc
    · obtain ⟨t,l,e⟩ := k
      exact ⟨t,fun _ => ⟨l,e⟩⟩
    exact ⟨0,fun a => (k a).elim⟩
  choose z v using inv
  have ct : ContinuousOn z c.closedArc := by
    rw [continuousOn_iff_isClosed]
    intro A cl
    refine ⟨c.run '' (c.dom ∩ A),
      ((isCompact_Icc.inter_right cl).image_of_continuousOn (h.2.1.mono inter_subset_left)).isClosed,?_⟩
    ext x
    constructor
    · exact fun k => ⟨⟨_,⟨(v _ k.2).1,k.1⟩,(v _ k.2).2⟩,k.2⟩
    rintro ⟨⟨t,⟨b,y⟩,rfl⟩,k⟩
    exact ⟨show z (c.run t) ∈ A by rw [h.1 (v _ k).1 b (v _ k).2]; exact y,k⟩
  let p := z ∘ d.run
  have sub : MapsTo d.run d.dom c.closedArc := fun _ a => m ⟨_,a,rfl⟩
  have w (i : d.dom) : p i.val ∈ c.dom ∧ c.run (p i.val) = d.run i.val :=
    v _ (sub i.property)
  have cont : ContinuousOn p d.dom := ct.comp hs.2.1 sub
  have eq : EqOn (c.run ∘ p) d.run d.dom := fun t a => (w ⟨t,a⟩).2
  have inj : InjOn p d.dom := by
    intro i hi j hj ij
    exact hs.1 hi hj ((eq hi).symm.trans ((congrArg c.run ij).trans (eq hj)))
  intro a ha b hb
  have q := u _ (w ⟨a,ha⟩).1 _ (w ⟨b,hb⟩).1
  rw [(w ⟨a,ha⟩).2,(w ⟨b,hb⟩).2] at q
  apply q.trans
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
          h.2.2 (p i) (w ⟨i,hi⟩).1 (p j) (w ⟨j,hj⟩).1 (m.monotoneOn hi hj ij)] at v
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (m.monotoneOn hi hj ij)),v]
    have L := m.antitoneOn.mono sub
    have im : p '' Icc i j = Icc (p j) (p i) :=
      Subset.antisymm (by
        rintro _ ⟨k,hk,rfl⟩
        exact ⟨m.antitoneOn (sub hk) hj hk.2,m.antitoneOn hi (sub hk) hk.1⟩)
        (intermediate_value_Icc' ij (cont.mono sub))
    rw [eVariationOn.comp_eq_of_antitoneOn c.run p L,im,
        h.2.2 (p j) (w ⟨j,hj⟩).1 (p i) (w ⟨i,hi⟩).1 (m.antitoneOn hi hj ij)] at v
    rw [abs_of_nonneg (sub_nonneg.mpr (m.antitoneOn hi hj ij)),v]
  rcases le_total a b with l|l
  · exact each a ha b hb l
  rw [abs_sub_comm,abs_sub_comm a]
  exact each b hb a ha l

end TropicalRR.After036
