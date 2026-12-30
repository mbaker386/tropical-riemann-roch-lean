module
public import TropicalRR.Proofs.Geometry.Profile
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable [MetricSpace X] (M : Model X) (e : M.Edge)

theorem varSplit (f : ℝ → X) {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) = eVariationOn f (Icc a c) := by
  simpa using eVariationOn.Icc_add_Icc f ab bc (mem_univ _)

theorem varUpper (f : ℝ → X) {a b : ℝ} (h : LipschitzOnWith 1 f (Icc a b)) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (b-a) := by
  simpa only [Function.comp_id,ENNReal.coe_one,one_mul,eVariationOn_id_Icc] using
    h.comp_eVariationOn_le (g := id) (s := Icc a b) (fun _ hx => hx)

theorem varHalf {a b : ℝ} (ha : a ∈ (M.edge e).dom) (hb : b ∈ (M.edge e).dom)
    (ab : a ≤ b) (w : b-a ≤ (M.edge e).len/2) :
    ENNReal.ofReal (b-a) ≤ eVariationOn (M.edge e).run (Icc a b) := by
  have v := eVariationOn.edist_le (M.edge e).run (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab)
  rw [edist_dist,halfExact M e ha hb (by rwa [abs_of_nonpos (sub_nonpos.mpr ab),neg_sub]),
    abs_of_nonpos (sub_nonpos.mpr ab),neg_sub] at v
  exact v

theorem edgeSegment : Segment (M.edge e) := by
  refine ⟨M.inj e,(chartLip M e).continuousOn,?_⟩
  intro a ha b hb ab
  refine le_antisymm (varUpper _ ((chartLip M e).mono (Icc_subset_Icc ha.1 hb.2))) ?_
  let m := (a+b)/2
  have am : a ≤ m := by unfold m; linarith
  have mb : m ≤ b := by unfold m; linarith
  have hm : m ∈ (M.edge e).dom := ⟨ha.1.trans am,mb.trans hb.2⟩
  have p := varHalf M e ha hm am (by unfold m; linarith [ha.1,hb.2])
  have q := varHalf M e hm hb mb (by unfold m; linarith [ha.1,hb.2])
  rw [← varSplit _ am mb,show b-a = (m-a)+(b-m) by linarith,
    ENNReal.ofReal_add (sub_nonneg.mpr am) (sub_nonneg.mpr mb)]
  exact add_le_add p q

theorem midTie (x : X) (hx : x ∈ (M.edge e).closedArc) :
    dist (M.edge e).src x = dist (M.edge e).dst x ↔
    x = (M.edge e).run ((M.edge e).len/2) := by
  obtain ⟨s,hs,rfl⟩ := hx
  rw [(coords M e hs).1]
  exact ⟨fun h => by rw [h],M.inj e hs (Ioo_subset_Icc_self (midInt _))⟩

theorem midLen : (M.edge e).len =
    2 * dist (M.edge e).src ((M.edge e).run ((M.edge e).len/2)) := by
  have h := halfExact M e (zeroDom _) (Ioo_subset_Icc_self (midInt _))
    (by rw [zero_sub,abs_neg,abs_of_pos (half_pos (M.edge e).pos)])
  rw [zero_sub,abs_neg,abs_of_pos (half_pos (M.edge e).pos)] at h
  unfold Chart.src
  linarith

end Geo
open Geo

theorem edgeGeometry :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (e : M.Edge),
    let c := M.edge e
    Segment c ∧ c.src ≠ c.dst ∧
    (∀ s ∈ c.dom, ∀ t ∈ c.dom, |s-t| ≤ c.len / 2 →
      dist (c.run s) (c.run t) = |s-t|) ∧
    (∀ p ∉ c.openArc, ∀ s ∈ c.dom, dist p (c.run s) =
      min (dist p c.src + s) (dist p c.dst + c.len - s)) ∧
    (∀ x ∈ c.closedArc, dist c.src x = dist c.dst x ↔ x = c.run (c.len/2)) ∧
    c.len = 2 * dist c.src (c.run (c.len/2)) ∧
    (∀ s ∈ c.dom, let x := c.run s
      s = if dist c.src x ≤ dist c.dst x then dist c.src x else c.len - dist c.dst x) := by
  intro X _ M e
  exact ⟨edgeSegment M e,endsNe M.toCells e,fun _ s _ t => halfExact M e s t,
    fun p hp _ hs => profile M e p hp hs,midTie M e,midLen M e,fun _ hs => (coords M e hs).2⟩

end TropicalRR
