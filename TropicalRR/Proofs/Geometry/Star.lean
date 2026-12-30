module
public import TropicalRR.Proofs.Geometry.Arms
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable [MetricSpace X] (M : Model X) (x : M.Vertex) {r : ℝ}

theorem starBall (hr : 0 < r) (small : ∀ e, 4*r ≤ (M.edge e).len) (y : X) :
    y ∈ Metric.ball x.val r ↔
      ∃ i : M.EndAt x.val, ∃ s ∈ Ico 0 r, (arm M i).run s = y := by
  constructor
  · intro hy
    obtain ⟨e,t,ht,rfl⟩ := arcCover M.toCells y
    have hx : x.val ∉ (M.edge e).openArc := fun h => offArc M e h x.property
    have sep {z} (v : z ∈ M.verts) (h : dist x.val z < r) : z = x.val := by
      by_contra n
      exact h.not_ge (vertexLower M hr (fun f => by linarith [small f]) x.property v (Ne.symm n))
    rw [Metric.mem_ball,dist_comm,profile M e x.val hx ht,min_lt_iff] at hy
    rcases hy with h|h
    · have a := sep (M.left_mem e) (by linarith [ht.1])
      exact ⟨⟨⟨e,false⟩,a⟩,t,⟨ht.1,by linarith [dist_nonneg (x := x.val) (y := (M.edge e).src)]⟩,rfl⟩
    have a := sep (M.right_mem e) (by linarith [ht.2])
    let i : M.EndAt x.val := ⟨⟨e,true⟩,(flipSrc _).trans a⟩
    refine ⟨i,(M.edge e).len-t,⟨sub_nonneg.mpr ht.2,?_⟩,?_⟩
    · linarith [dist_nonneg (x := x.val) (y := (M.edge e).dst)]
    change (M.edge e).run ((M.edge e).len-((M.edge e).len-t)) = _
    rw [sub_sub_cancel]
  rintro ⟨i,s,⟨a,b⟩,rfl⟩
  rwa [Metric.mem_ball,armCenter M i a (by linarith [small i.val.1])]

theorem starPair (hr : 0 < r) (small : ∀ e, 4*r ≤ (M.edge e).len) (i j : M.EndAt x.val)
    (s : ℝ) (hs : s ∈ Icc 0 r) (t : ℝ) (ht : t ∈ Icc 0 r) :
    dist ((arm M i).run s) ((arm M j).run t) = if i = j then |s-t| else s+t := by
  have wide (e : M.Edge) : r ≤ (M.edge e).len := by linarith [small e]
  have a : s ∈ (M.edge i.val.1).dom := ⟨hs.1,hs.2.trans (wide _)⟩
  have b : t ∈ (M.edge j.val.1).dom := ⟨ht.1,ht.2.trans (wide _)⟩
  split_ifs with eq
  · subst j
    apply armExact M i a b
    exact abs_le.mpr ⟨by linarith [small i.val.1,hs.1,ht.2],
      by linarith [small i.val.1,hs.2,ht.1]⟩
  have out : (arm M i).run s ∉ (M.edge j.val.1).openArc := by
    intro h
    exact diffArm M eq (uniqueEdge (C := M.toCells) (e := i.val.1) (f := j.val.1)
      (openAt M _ (armClosed M i a) (offArc M _ h)) h)
  rw [facing M j _ out b,armCenter M i hs.1 (by linarith [small i.val.1,hs.2])]
  apply min_eq_left
  have pos : 0 ≤ dist ((arm M i).run s) (arm M j).dst := dist_nonneg
  linarith [small j.val.1,hs.2,ht.2]

end Geo
open Geo

theorem smallStar :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (x : M.Vertex),
    let c := fun i : M.EndAt x.val => (M.edge i.val.1).orient i.val.2
    ∃ r : ℝ, 0 < r ∧ (∀ i, 2*r < (c i).len) ∧
      (∀ y, y ∈ Metric.ball x.val r ↔ ∃ i, ∃ s ∈ Ico 0 r, (c i).run s = y) ∧
      ∀ i j, ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 r,
        dist ((c i).run s) ((c j).run t) = if i = j then |s-t| else s+t := by
  intro X _ M x
  obtain ⟨d,h,b⟩ := shortest M.toAtlas
  let r := d / 4
  have pos : 0 < r := by unfold r; linarith
  have small (e) : 4*r ≤ (M.edge e).len := by unfold r; linarith [b e]
  refine ⟨r,pos,?_,starBall M x pos small,starPair M x pos small⟩
  intro i
  change 2*r < (arm M i).len
  rw [armLength]
  linarith [small i.val.1]

end TropicalRR
