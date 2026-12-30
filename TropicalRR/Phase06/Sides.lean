module
public import TropicalRR.Phase06.Cut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {c : Chart X}

omit [MetricSpace X] in
theorem afterDom (s : c.interior) {t : ℝ} (h : t ∈ (c.after s).dom) :
    s.val + t ∈ c.dom := by
  change 0 ≤ t ∧ t ≤ c.len - s.val at h
  exact ⟨add_nonneg s.property.1.le h.1,by linarith [h.2]⟩

theorem afterSegment (h : Segment c) (s : c.interior) : Segment (c.after s) := by
  let f (t : ℝ) := s.val + t
  have q : Monotone f := fun _ _ h => add_le_add_right h _
  have ct : Continuous f := continuous_const.add continuous_id
  refine ⟨fun a ha b hb e => add_left_cancel (h.1 (afterDom s ha) (afterDom s hb) e),
    h.2.1.comp ct.continuousOn (fun _ u => afterDom s u),?_⟩
  intro a ha b hb ab
  have eq : f '' Icc a b = Icc (f a) (f b) :=
    Subset.antisymm (fun _ ⟨_,u,e⟩ => e ▸ ⟨q u.1,q u.2⟩)
      (intermediate_value_Icc ab ct.continuousOn)
  change eVariationOn (c.run ∘ f) _ = _
  rw [eVariationOn.comp_eq_of_monotoneOn _ f (q.monotoneOn _),eq,
    h.2.2 _ (afterDom s ha) _ (afterDom s hb) (q ab)]
  simp

theorem beforeSegment (h : Segment c) (s : c.interior) : Segment (c.before s) := by
  have a : (c.before s).dom ⊆ c.dom := Icc_subset_Icc le_rfl s.property.2.le
  exact ⟨h.1.mono a,h.2.1.mono a,fun _ p _ q => h.2.2 _ (a p) _ (a q)⟩

theorem sidesNe (h : Segment c) (s : c.interior) :
    ¬ SameGerm (c.after s) (c.before s).flip := by
  rintro ⟨r,p,a,b,e⟩
  change r ≤ s.val at b
  have u : s.val - r ∈ c.dom :=
    ⟨sub_nonneg.mpr b,(sub_le_self _ p.le).trans s.property.2.le⟩
  have k := h.1 (afterDom s ⟨p.le,a⟩) u (e r ⟨p.le,le_rfl⟩)
  linarith

theorem twoDirections {a b : Chart X} {x : X} (p : Segment a) (ax : a.src = x)
    (q : Segment b) (bx : b.src = x) (n : ¬ SameGerm a b) (d : ¬ Branch x) :
    Directions x ![a,b] := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨p,ax⟩
    exact ⟨q,bx⟩
  · intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (n e).elim
    · exact (n (germSymm e)).elim
    · rfl
  intro t h tx
  by_cases u : SameGerm t a
  · exact ⟨0,u⟩
  by_cases v : SameGerm t b
  · exact ⟨1,v⟩
  exfalso
  apply d
  refine ⟨![a,b,t],?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨p,ax⟩
    · exact ⟨q,bx⟩
    · exact ⟨h,tx⟩
  intro i j e
  fin_cases i <;> fin_cases j
  · rfl
  · exact (n e).elim
  · exact (u (germSymm e)).elim
  · exact (n (germSymm e)).elim
  · rfl
  · exact (v (germSymm e)).elim
  · exact (u e).elim
  · exact (v e).elim
  · rfl

theorem sides (h : Segment c) (s : c.interior) (d : ¬ Branch (c.run s.val)) :
    Directions (c.run s.val) ![c.after s,(c.before s).flip] :=
  twoDirections (afterSegment h s) (by simp [Chart.src,Chart.after])
    (flipSegment (beforeSegment h s)) (flipSrc _) (sidesNe h s) d

end TropicalRR.After036
