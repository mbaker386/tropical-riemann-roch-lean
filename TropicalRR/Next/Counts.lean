module
public import TropicalRR.Next.Divisor
public import TropicalRR.Next.Interior
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] (M : Model X)

theorem endSum (x : X) (w : M.Edge → Bool → ℤ) :
    (∑ i : M.EndAt x, w i.val.1 i.val.2) =
    ∑ e, ((if (M.edge e).src = x then w e false else 0) +
          (if (M.edge e).dst = x then w e true else 0)) := by
  let p := fun i : M.Edge × Bool => ((M.edge i.1).orient i.2).src = x
  have k := Finset.sum_subtype (p := p) (F := inferInstanceAs (Fintype (M.EndAt x))) (Finset.univ.filter p) (by simp)
    (fun i => w i.1 i.2)
  rw [← k,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool,add_comm]
  simp [p,Chart.orient,flipSrc]

theorem endCount (x : X) :
    (Nat.card (M.EndAt x) : ℤ) =
      ∑ e, ((if (M.edge e).src = x then (1:ℤ) else 0) +
        (if (M.edge e).dst = x then (1:ℤ) else 0)) := by
  simpa only [Nat.card_eq_fintype_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    endSum M x (fun _ _ => 1)

theorem canonCoeff (x : X) : canonicalOn M x = (M.valence x : ℤ) - 2 := by
  simp only [canonicalOn,point,Finsupp.sub_apply,Finsupp.finsetSum_apply,Finsupp.add_apply,
    Finsupp.smul_apply,Finsupp.single_apply,Finset.sum_ite_eq',smul_eq_mul,← endCount]
  by_cases m : x ∈ M.verts
  · simp [Model.valence,m]
  have zero : (Nat.card (M.EndAt x) : ℤ) = 0 := by
    rw [endCount]
    apply Finset.sum_eq_zero
    intro e _
    simp [show (M.edge e).src ≠ x from fun h => m (h ▸ M.left_mem e),
      show (M.edge e).dst ≠ x from fun h => m (h ▸ M.right_mem e)]
  rw [zero]
  simp [Model.valence,m]

theorem canonSupport : Supports M (canonicalOn M) := by
  apply supportIff.mpr
  intro x h
  simp [canonCoeff,Model.valence,h]

theorem canonDegree : degree (canonicalOn M) = 2 * genusOn M - 2 := by
  simp [degree,canonicalOn,point,genusOn,map_zsmul,Finsupp.degree_single,Model.Edge]
  linarith

theorem valenceEq (N : Model X) (x : X) : M.valence x = N.valence x := by
  obtain ⟨P,v,_⟩ := cut M {x}
  have h : x ∈ P.verts := by simp [v]
  exact (markValence M P x h).trans (markValence N P x h).symm

theorem canonEq (N : Model X) : canonicalOn M = canonicalOn N := by
  ext x
  rw [canonCoeff,canonCoeff,valenceEq M N]

theorem genusEq (N : Model X) : genusOn M = genusOn N := by
  have e := congrArg degree (canonEq M N)
  rw [canonDegree,canonDegree] at e
  omega

end TropicalRR.Next
