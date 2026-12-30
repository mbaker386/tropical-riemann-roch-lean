module
public import TropicalRR.Phase06.TailEquiv
public import TropicalRR.Phase06.IntervalExample
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo After026 After036
variable [MetricSpace X] {a l : Chart X}

theorem tailValences (g : IsMetricGraph X) (h : TailAndCircle a l) (s : l.interior) (x : X) :
    ((tailModel g h s).valence x : ℤ) =
      if x = a.src then 1 else if x = a.dst then 3 else 2 := by
  let M := tailModel g h s
  have i := initialNe (tailShape h)
  have j : a.src ≠ l.run s.val := fun e =>
    initialOff (tailShape h) ⟨_,Ioo_subset_Icc_self s.property,e.symm⟩
  have k : l.run s.val ≠ a.dst := circleOff (tailShape h) ⟨_,s.property,rfl⟩
  have ends := endCount M x
  change _ = ∑ e : Fin 3, ((if (M.edge e).src = x then (1:ℤ) else 0) +
        (if (M.edge e).dst = x then (1:ℤ) else 0)) at ends
  rw [Fin.sum_univ_three] at ends
  change _ = ((if a.src = x then 1 else 0) + (if a.dst = x then 1 else 0)) +
    ((if l.src = x then 1 else 0) + (if l.run s.val = x then 1 else 0)) +
    ((if (l.after s).src = x then 1 else 0) + (if (l.after s).dst = x then 1 else 0)) at ends
  rw [afterStart,afterFinish,h.2.2.1,h.2.2.2.1] at ends
  change (M.valence x : ℤ) = _
  rw [Model.valence]
  by_cases v : x ∈ M.verts
  · rw [ite_eq_left v,ends]
    change x ∈ ({a.src,a.dst,l.run s.val} : Finset X) at v
    simp only [Finset.mem_insert,Finset.mem_singleton] at v
    rcases v with rfl|rfl|rfl <;> norm_num [i,i.symm,j,j.symm,k,k.symm]
  have y : x ≠ a.src := fun e => v (e.symm ▸ M.left_mem (0:Fin 3))
  have z : x ≠ a.dst := fun e => v (e.symm ▸ M.right_mem (0:Fin 3))
  simp [v,y,z]

theorem tailCanonical (g : IsMetricGraph X) (h : TailAndCircle a l) :
    canonical g = point a.dst - point a.src := by
  ext x
  let s : l.interior := ⟨_,midInt l⟩
  rw [canonicalAt g (tailModel g h s),tailValences]
  have i := initialNe (tailShape h)
  by_cases u : x = a.src
  · subst x
    norm_num [point,Finsupp.single_apply,i.symm]
  by_cases w : x = a.dst
  · subst x
    norm_num [point,Finsupp.single_apply,i,i.symm]
  norm_num [point,Finsupp.single_apply,u,Ne.symm u,w,Ne.symm w]

theorem intervalDegree (g : IsMetricGraph X) (h : UnitInterval a) :
    degree (canonical g) = -2 := by
  let C := oneEdge a h.1.1 h.2.2
  let M : Model X := ⟨C,segmentMetric g C (fun _ => h.1)⟩
  have ne : a.src ≠ a.dst := fun e => a.pos.ne (h.1.1 (zeroDom a) (lenDom a) e)
  have v : M.verts.card = 2 := by
    change ({a.src,a.dst} : Finset X).card = 2
    simp [ne]
  rw [canonical,canonEq _ M,canonDegree,genusOn,v,show M.size = 1 from rfl]
  norm_num

end TropicalRR.After044
