module
public import TropicalRR.Phase07.Neighborhood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open TropicalRR.Interval I01 After036 Geo
variable [MetricSpace X] {f : X → ℝ} {c : Chart X}

theorem rightPiece (h : ∀ d, Segment d → ∃ m, HasOutgoing f d m) (p : Segment c)
    (x : c.dom) :
    ∃ (b : ℝ) (m : ℤ), x.val < b ∧ ∀ y ∈ c.dom, x.val ≤ y → y ≤ b →
      f (c.run y) = f (c.run x.val) + m*(y - x.val) := by
  rcases x.property.2.eq_or_lt with e|lt
  · refine ⟨x.val + 1,0,by linarith,fun y hy xy _ => ?_⟩
    rw [le_antisymm (hy.2.trans_eq e.symm) xy]
    simp
  rcases x.property.1.eq_or_lt with e|pos
  · obtain ⟨m,r,u,_,w⟩ := h c p
    refine ⟨r,m,e.symm.trans_lt u,fun y hy _ yb => ?_⟩
    rw [← e,sub_zero]
    exact w y ⟨hy.1,yb⟩
  let s : c.interior := ⟨x.val,pos,lt⟩
  obtain ⟨m,r,u,_,w⟩ := h _ (afterSegment p s)
  refine ⟨x.val+r,m,by linarith,fun y _ xy yb => ?_⟩
  have k := w (y-x.val) ⟨sub_nonneg.mpr xy,by linarith⟩
  change f (c.run (x.val+(y-x.val))) = f (c.run (x.val+0)) + _ at k
  rwa [show x.val+(y-x.val) = y by ring,add_zero] at k

theorem leftPiece (h : ∀ d, Segment d → ∃ m, HasOutgoing f d m) (p : Segment c)
    (x : c.dom) :
    ∃ (a : ℝ) (m : ℤ), a < x.val ∧ ∀ y ∈ c.dom, a ≤ y → y ≤ x.val →
      f (c.run y) = f (c.run x.val) + m*(y - x.val) := by
  obtain ⟨b,m,e,w⟩ := rightPiece h (flipSegment p) ⟨_,flipDom c x.property⟩
  change c.len-x.val < b at e
  refine ⟨c.len-b,-m,by linarith,fun y hy ay yx => ?_⟩
  have k := w _ (flipDom c hy) (sub_le_sub le_rfl yx) (by linarith)
  change f (c.run (c.len-(c.len-y))) = f (c.run (c.len-(c.len-x.val))) +
    m * ((c.len-y) - (c.len-x.val)) at k
  rw [sub_sub_cancel,sub_sub_cancel] at k
  rw [k,Int.cast_neg]
  ring

theorem finiteGerms (h : ∀ d, Segment d → ∃ m, HasOutgoing f d m) (p : Segment c) :
    IntegralPL c.len (f ∘ c.run) := by
  choose a m lt left using leftPiece h p
  choose b n gt right using rightPiece h p
  let U (x : c.dom) := Ioo (a x) (b x)
  obtain ⟨t,v⟩ := (show IsCompact c.dom from isCompact_Icc).elim_finite_subcover U
    (fun _ => isOpen_Ioo) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,lt ⟨y,hy⟩,gt ⟨y,hy⟩⟩)
  apply fromBreaks c.pos ((t.image a ∪ t.image b) ∪ t.image Subtype.val)
  intro l r hl lr hr gap
  obtain ⟨z,lz,zr⟩ := exists_between lr
  obtain ⟨x,hx,u⟩ := mem_iUnion₂.mp (v (show z ∈ c.dom from ⟨hl.trans lz.le,zr.le.trans hr⟩))
  have al : a x ≤ l := le_of_not_gt fun e =>
    gap _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a hx)))
      ⟨e,u.1.trans zr⟩
  have rb : r ≤ b x := le_of_not_gt fun e =>
    gap _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b hx)))
      ⟨lz.trans u.2,e⟩
  have cut : x.val ∉ Ioo l r :=
    gap _ (Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hx))
  have dom : Icc l r ⊆ c.dom := Icc_subset_Icc hl hr
  have dl : l ∈ c.dom := ⟨hl,lr.le.trans hr⟩
  rcases le_or_gt x.val l with w|w
  · refine ⟨n x,fun y hy => ?_⟩
    simp only [Function.comp_apply,right x y (dom hy) (w.trans hy.1) (hy.2.trans rb),
      right x l dl w (lr.le.trans rb)]
    ring
  have rx : r ≤ x.val := le_of_not_gt (fun e => cut ⟨w,e⟩)
  refine ⟨m x,fun y hy => ?_⟩
  simp only [Function.comp_apply,left x y (dom hy) (al.trans hy.1) (hy.2.trans rx),
    left x l dl al w.le]
  ring

end TropicalRR.After044
