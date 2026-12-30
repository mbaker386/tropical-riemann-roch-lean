module
public import TropicalRR.Phase07.AffineArms
public import TropicalRR.Phase06.LoopMetric
public import TropicalRR.Phase06.IntervalForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open After026 After036 Geo
variable [MetricSpace X] {c : Chart X}

theorem intervalInterior (g : IsMetricGraph X) (h : Segment c) (v : c.closedArc = univ)
    (x : X) (hx : x ∈ c.openArc) : ¬Branch x := by
  let C := oneEdge c h.1 v
  let M : Model X := ⟨C,segmentMetric g C (fun _ => h)⟩
  have k : x ∉ M.verts := offArc M ⟨0,M.nonempty⟩ hx
  obtain ⟨N,_,incl,_⟩ := simpleRefinement M {x}
  have n : x ∈ N.verts := incl (Finset.mem_singleton_self x)
  rw [branchNumber n,← markValence M N x n,Model.valence,ite_eq_right k]
  decide

theorem halvesMeet (h : Segment c) (s : c.interior) :
    (c.after s).closedArc ∩ (c.before s).flip.closedArc ⊆ {c.run s.val} := by
  rintro x ⟨⟨a,ha,rfl⟩,b,hb,eq⟩
  change c.run (s.val-b) = c.run (s.val+a) at eq
  change 0 ≤ b ∧ b ≤ s.val at hb
  have hsb : s.val-b ∈ c.dom := ⟨sub_nonneg.mpr hb.2,(sub_le_self _ hb.1).trans s.property.2.le⟩
  have k := h.1 hsb (afterDom s ha) eq
  exact congrArg c.run (show s.val + a = s.val by linarith [ha.1,hb.1])

def halfStar (g : IsMetricGraph X) (h : Segment c) (v : c.closedArc = univ)
    (s : c.interior) : Star (0 : Divisor X) where
  center := c.run s.val
  n := 2
  pos := by decide
  arm := ![c.after s,(c.before s).flip]
  directions := sides h s (intervalInterior g h v _ ⟨_,s.property,rfl⟩)
  meet i j e := by
    fin_cases i <;> fin_cases j
    · exact (e rfl).elim
    · exact halvesMeet h s
    · rw [inter_comm]
      exact halvesMeet h s
    exact (e rfl).elim
  clear i x hx := by
    refine ⟨intervalInterior g h v _ ?_,rfl⟩
    fin_cases i
    · obtain ⟨t,ht,rfl⟩ := hx
      change 0 < t ∧ t < c.len - s.val at ht
      exact ⟨s.val+t,⟨add_pos s.property.1 ht.1,by linarith [ht.2]⟩,rfl⟩
    obtain ⟨t,ht,rfl⟩ := hx
    change 0 < t ∧ t < s.val at ht
    exact ⟨s.val-t,⟨sub_pos.mpr ht.2,(sub_lt_self _ ht.1).trans s.property.2⟩,rfl⟩

theorem bothHalves (g : IsMetricGraph X) (h : Segment c) (v : c.closedArc = univ)
    (s : c.interior) : (halfStar g h v s).region = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨t,ht,rfl⟩ := show x ∈ c.closedArc by rw [v]; trivial
  rcases le_total s.val t with e|e
  · exact ⟨(0 : Fin 2),t-s.val,⟨sub_nonneg.mpr e,sub_le_sub ht.2 le_rfl⟩,
      congrArg c.run (show s.val + (t-s.val) = t by ring)⟩
  exact ⟨(1 : Fin 2),s.val-t,⟨sub_nonneg.mpr e,sub_le_self _ ht.1⟩,
    congrArg c.run (sub_sub_cancel _ _)⟩

end TropicalRR.After044
