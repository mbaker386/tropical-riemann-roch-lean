module
public import TropicalRR.Proofs.Geometry.Paste
import Mathlib.Tactic.Linarith

public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

theorem constEdge (A : Atlas X) (v : ℝ) : A.EdgeLip (fun _ => v) :=
  edgeIff.mpr (by intros; simp [abs_nonneg])

theorem absBound (s t a : ℝ) : abs (|s-a| - |t-a|) ≤ |s-t| := by
  rw [abs_le]
  constructor
  · linarith [abs_sub_le t s a,abs_sub_comm s t]
  linarith [abs_sub_le s t a]

theorem peak (C : Cells X) {x : X} (hx : x ∉ C.verts) :
    ∃ h, C.EdgeLip h ∧ ∀ y, x ≠ y → h y < h x := by
  obtain ⟨e,a,ha,rfl⟩ := C.cover _ hx
  let r := min a ((C.edge e).len - a)
  have hr : 0 < r := lt_min ha.1 (sub_pos.mpr ha.2)
  let g (s : ℝ) := max 0 (r - |s-a|)
  have left : g 0 = 0 := by
    simp only [g,zero_sub,abs_neg,abs_of_pos ha.1]
    exact max_eq_left (sub_nonpos.mpr (min_le_left _ _))
  have right : g (C.edge e).len = 0 := by
    unfold g
    rw [abs_of_pos (sub_pos.mpr ha.2)]
    exact max_eq_left (sub_nonpos.mpr (min_le_right _ _))
  have lip : ∀ s ∈ (C.edge e).dom, ∀ t ∈ (C.edge e).dom, |g s - g t| ≤ |s-t| := by
    intro s _ t _
    apply maxBound (by simp [abs_nonneg])
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact absBound s t a
  obtain ⟨h,hl,out,he⟩ := modifyEdge C e (constEdge _ 0) g left right lip
  refine ⟨h,hl,fun y ne => ?_⟩
  have top : h ((C.edge e).run a) = r := by rw [he a (Ioo_subset_Icc_self ha)]; simp [g,hr.le]
  rw [top]
  by_cases hy : y ∈ (C.edge e).openArc
  · obtain ⟨s,hs,rfl⟩ := hy
    rw [he s (Ioo_subset_Icc_self hs)]
    exact max_lt hr (sub_lt_self _ (abs_pos.mpr (sub_ne_zero.mpr fun e => ne (by rw [e]))))
  rw [out y hy]
  exact hr

theorem shortest (A : Atlas X) : ∃ r : ℝ, 0 < r ∧ ∀ e, r ≤ (A.edge e).len := by
  obtain ⟨e,_,h⟩ := Finset.exists_min_image Finset.univ (fun e => (A.edge e).len)
    ⟨⟨0,A.nonempty⟩,Finset.mem_univ _⟩
  exact ⟨_,(A.edge e).pos,fun i => h i (Finset.mem_univ _)⟩

/-- Extend endpoint heights in a common short interval by cones from the ends. -/
theorem vertexExt (C : Cells X) (b : X → ℝ) {r : ℝ}
    (hr : ∀ e, r ≤ (C.edge e).len) (hb : ∀ x, b x ∈ Icc 0 r) :
    ∃ h, C.EdgeLip h ∧ ∀ x ∈ C.verts, h x = b x := by
  let g (e : C.Edge) (s : ℝ) :=
    max (b (C.edge e).src - s) (b (C.edge e).dst - ((C.edge e).len-s))
  have small (e : C.Edge) (x y) : b x - (C.edge e).len ≤ b y :=
    (sub_nonpos.mpr ((hb x).2.trans (hr e))).trans (hb y).1
  obtain ⟨h,v,u⟩ := paste C b g
    (by intro e; simp only [g,sub_zero]; exact max_eq_left (small e _ _))
    (by intro e; simp only [g,sub_self,sub_zero]; exact max_eq_right (small e _ _))
  refine ⟨h,edgeIff.mpr ?_,v⟩
  intro e s hs t ht
  rw [u _ _ hs,u _ _ ht]
  apply maxBound
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
  · rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_left]

theorem separate (C : Cells X) (x y : X) (ne : x ≠ y) :
    ∃ h, C.EdgeLip h ∧ h x ≠ h y := by
  classical
  by_cases vx : x ∈ C.verts
  · by_cases vy : y ∈ C.verts
    · obtain ⟨r,hr,hs⟩ := shortest C.toAtlas
      let b (z : X) := if z = x then r else 0
      obtain ⟨h,l,v⟩ := vertexExt C b hs (by intro z; unfold b; split <;> simp [hr.le])
      refine ⟨h,l,?_⟩
      rw [v _ vx,v _ vy]
      simp [b,Ne.symm ne,hr.ne']
    obtain ⟨h,l,v⟩ := peak C vy
    exact ⟨h,l,(v _ (Ne.symm ne)).ne⟩
  obtain ⟨h,l,v⟩ := peak C vx
  exact ⟨h,l,(v _ ne).ne'⟩

theorem dcPos (C : Cells X) (x y : X) (ne : x ≠ y) : 0 < C.chainDist x y := by
  obtain ⟨h,l,n⟩ := separate C x y ne
  exact (abs_pos.mpr (sub_ne_zero.mpr n)).trans_le ((dcLip (linked C) h).mp l x y)

@[expose, instance_reducible]
def chainMetric (C : Cells X) : MetricSpace X where
  dist := C.chainDist
  dist_self := dcSelf (linked C)
  dist_comm := dcComm (linked C)
  dist_triangle := dcTri (linked C)
  eq_of_dist_eq_zero := fun {x y} h => by_contra fun n => (dcPos C x y n).ne' h

end Geo
open Geo

theorem chainGeometry :
  ∀ {X : Type u} (A : Cells X),
    (∀ x y, (A.costs x y).Nonempty ∧ IsGLB (A.costs x y) (A.chainDist x y)) ∧
    (∀ x y, x ≠ y → 0 < A.chainDist x y) ∧
    (∀ h : X → ℝ, A.EdgeLip h ↔ ∀ x y, |h x - h y| ≤ A.chainDist x y) := by
  intro X C
  exact ⟨fun x y => ⟨linked C x y,glb (linked C) x y⟩,dcPos C,dcLip (linked C)⟩

end TropicalRR
