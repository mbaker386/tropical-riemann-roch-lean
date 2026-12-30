module
public import TropicalRR.Proofs.Geometry.Chains
import Mathlib.Tactic.Linarith

public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable {C : Cells X} {x : X} {e f : C.Edge} {s t : ℝ}

theorem notVertex (C : Cells X) (e : C.Edge) {s : ℝ} (hs : s ∈ (C.edge e).interior) :
    (C.edge e).run s ∉ C.verts := fun hv => disjoint_left.mp (C.off e) ⟨_,hs,rfl⟩ hv

theorem uniqueEdge (a : x ∈ (C.edge e).openArc) (b : x ∈ (C.edge f).openArc) : e = f :=
  by_contra fun ne => disjoint_left.mp (C.disjoint _ _ ne) a b

theorem endsNe (C : Cells X) (e : C.Edge) : (C.edge e).src ≠ (C.edge e).dst :=
  fun h => (C.edge e).pos.ne (C.inj e (zeroDom _) (lenDom _) h)

theorem splitDom {c : Chart X} (hs : s ∈ c.dom) :
    s = 0 ∨ s = c.len ∨ s ∈ c.interior :=
  or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun k =>
    ⟨hs.1.lt_of_ne (Ne.symm h),hs.2.lt_of_ne k⟩

theorem openInClosed (c : Chart X) : c.openArc ⊆ c.closedArc :=
  image_mono Ioo_subset_Icc_self

theorem arcCover (C : Cells X) (x : X) : ∃ e, x ∈ (C.edge e).closedArc :=
  allArcs C.connected C.cover x

theorem interiorOf (C : Cells X) (e : C.Edge) (hs : s ∈ (C.edge e).dom)
    (hx : (C.edge e).run s ∉ C.verts) : s ∈ (C.edge e).interior := by
  rcases splitDom hs with rfl|rfl|hi
  · exact (hx (C.left_mem e)).elim
  · exact (hx (C.right_mem e)).elim
  exact hi

/-- Paste arbitrary edge data that agree with the assigned endpoint values. -/
theorem paste {Y : Type v} (C : Cells X) (b : X → Y) (g : C.Edge → ℝ → Y)
    (l : ∀ e, g e 0 = b (C.edge e).src)
    (r : ∀ e, g e (C.edge e).len = b (C.edge e).dst) :
    ∃ h : X → Y, (∀ x ∈ C.verts, h x = b x) ∧
      ∀ e, ∀ s ∈ (C.edge e).dom, h ((C.edge e).run s) = g e s := by
  classical
  have aux : ∀ x, ∃ y : Y, (x ∈ C.verts → y = b x) ∧
      ∀ e, ∀ s ∈ (C.edge e).dom, (C.edge e).run s = x → y = g e s := by
    intro x
    by_cases vx : x ∈ C.verts
    · refine ⟨b x,fun _ => rfl,?_⟩
      rintro e s hs rfl
      rcases splitDom hs with rfl|rfl|hi
      · exact (l e).symm
      · exact (r e).symm
      exact (notVertex C e hi vx).elim
    obtain ⟨e,s,hs,rfl⟩ := C.cover x vx
    refine ⟨g e s,fun v => (vx v).elim,?_⟩
    intro f t ht eq
    have h : f = e := uniqueEdge (C := C) (e := f) (f := e)
      ⟨_,interiorOf C f ht (eq ▸ vx : (C.edge f).run t ∉ C.verts),eq⟩ ⟨_,hs,rfl⟩
    subst f
    rw [C.inj e ht (Ioo_subset_Icc_self hs) eq]
  choose h hh using aux
  exact ⟨h,fun x hx => (hh x).1 hx,fun e s hs => (hh _).2 e s hs rfl⟩

theorem maxBound {a b c d u : ℝ} (h : |a-b| ≤ u) (k : |c-d| ≤ u) :
    |max a c - max b d| ≤ u := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨k1,k2⟩ := abs_le.mp k
  rw [abs_le]
  constructor
  · have q : max b d ≤ u + max a c := max_le
      (by linarith [le_max_left a c]) (by linarith [le_max_right a c])
    linarith
  · have q : max a c ≤ u + max b d := max_le
      (by linarith [le_max_left b d]) (by linarith [le_max_right b d])
    linarith

theorem minBound {a b c d u : ℝ} (h : |a-b| ≤ u) (k : |c-d| ≤ u) :
    |min a c - min b d| ≤ u := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨k1,k2⟩ := abs_le.mp k
  rw [abs_le]
  constructor
  · have q : min b d - u ≤ min a c := le_min
      (by linarith [min_le_left b d]) (by linarith [min_le_right b d])
    linarith
  · have q : min a c - u ≤ min b d := le_min
      (by linarith [min_le_left a c]) (by linarith [min_le_right a c])
    linarith

/-- Change a single edge while leaving the whole complement of its interior fixed. -/
theorem modifyEdge (C : Cells X) (e : C.Edge) {b : X → ℝ} (hb : C.EdgeLip b)
    (g : ℝ → ℝ) (l : g 0 = b (C.edge e).src) (r : g (C.edge e).len = b (C.edge e).dst)
    (hg : ∀ s ∈ (C.edge e).dom, ∀ t ∈ (C.edge e).dom, |g s - g t| ≤ |s-t|) :
    ∃ h, C.EdgeLip h ∧ (∀ x ∉ (C.edge e).openArc, h x = b x) ∧
      ∀ s ∈ (C.edge e).dom, h ((C.edge e).run s) = g s := by
  classical
  let G (f : C.Edge) (s : ℝ) := if f = e then g s else b ((C.edge f).run s)
  obtain ⟨h,hv,he⟩ := paste C b G
    (by intro f; by_cases eq : f = e <;> simp [G,eq,l,Chart.src])
    (by intro f; by_cases eq : f = e <;> simp [G,eq,r,Chart.dst])
  refine ⟨h,edgeIff.mpr ?_,?_,by intro s hs; rw [he _ _ hs]; simp [G]⟩
  · intro f s hs t ht
    rw [he _ _ hs,he _ _ ht]
    by_cases eq : f = e
    · subst f; simpa [G] using hg s hs t ht
    simpa [G,eq] using edgeIff.mp hb f s hs t ht
  intro x hx
  by_cases v : x ∈ C.verts
  · exact hv _ v
  obtain ⟨f,s,hs,rfl⟩ := C.cover _ v
  have ne : f ≠ e := by rintro rfl; exact hx ⟨s,hs,rfl⟩
  rw [he _ _ (Ioo_subset_Icc_self hs)]
  simp [G,ne]

end Geo
end TropicalRR
