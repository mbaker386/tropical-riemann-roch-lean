module
public import TropicalRR.Next.Assemble
public import TropicalRR.Proofs.Interval.Coefficient
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open TropicalRR.Interval I01
variable [MetricSpace X] (M : Model X) (f : RationalFunction X)

theorem outsidePrincipal (e : M.Edge) (x : X) (h : x ∈ (M.edge e).openArc)
    {D : M.Edge → Divisor X} (hd : ∀ j, HasPieceDivisor (M.edge j)
      (f.val ∘ (M.edge j).run) (D j)) (s : principal f = ∑ j, D j) :
    principal f x = D e x := by
  rw [s,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_single_of_mem e (Finset.mem_univ _)
  intro j _ ne
  exact outside (hd j) (fun q => ne (uniqueEdge (openAt M j q (offArc M e h)) h))

theorem insideCoeff (e : M.Edge) (t : ℝ) (ht : t ∈ (M.edge e).interior) :
    InteriorCoeff (M.edge e).len (f.val ∘ (M.edge e).run) t (principal f ((M.edge e).run t)) := by
  obtain ⟨D,h,k⟩ := onModel M f
  have a := onEdge M f e
  refine ⟨_,_,leftAt a ⟨ht.1,ht.2.le⟩,rightAt a ⟨ht.1.le,ht.2⟩,?_⟩
  rw [outsidePrincipal M f e _ ⟨t,ht,rfl⟩ h k,coefficient (M.inj e) (h e) (Ioo_subset_Icc_self ht)]
  ring

theorem oneTerm (x : M.Vertex) (e : M.Edge) (D : Divisor X)
    (h : HasPieceDivisor (M.edge e) (f.val ∘ (M.edge e).run) D) :
    D x.val = -((if M.start e = x then rightVal (M.edge e).len (f.val ∘ (M.edge e).run) 0 else 0) +
      (if M.finish e = x then leftVal (M.edge e).len (f.val ∘ (M.edge e).run) (M.edge e).len else 0)) := by
  have n : M.start e ≠ M.finish e := fun eq => endsNe M.toCells e (congrArg Subtype.val eq)
  by_cases l : M.start e = x
  · subst x
    change D ((M.edge e).run 0) = _
    rw [coefficient (M.inj e) h (zeroDom _),leftZero,ite_eq_left rfl,ite_eq_right n.symm]
    ring
  by_cases r : M.finish e = x
  · subst x
    change D ((M.edge e).run (M.edge e).len) = _
    rw [coefficient (M.inj e) h (lenDom _),rightEnd,ite_eq_right n,ite_eq_left rfl]
    ring
  rw [ite_eq_right l,ite_eq_right r,add_zero,neg_zero]
  apply outside h
  intro q
  rcases diffEnds q (fun a => offArc M e a x.property) with u|u
  · exact l (Subtype.ext u.symm)
  exact r (Subtype.ext u.symm)

theorem vertexFormula (x : M.Vertex) :
    principal f x.val = -(∑ e : M.Edge,
      ((if M.start e = x then rightVal (M.edge e).len (f.val ∘ (M.edge e).run) 0 else 0) +
       (if M.finish e = x then leftVal (M.edge e).len (f.val ∘ (M.edge e).run) (M.edge e).len else 0))) := by
  obtain ⟨D,h,k⟩ := onModel M f
  rw [k,Finsupp.finsetSum_apply,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => oneTerm M f x i _ (h i))

theorem divDegree (m : M.Edge → ℤ) : degree (divOn M m) = 0 := by
  simp [degree,divOn,contribution]

theorem divAt (m : M.Edge → ℤ) (x : X) :
    divOn M m x = -(∑ i : M.EndAt x, outOn M m x i) := by
  rw [show (∑ i : M.EndAt x, outOn M m x i) =
       ∑ i : M.EndAt x, signed i.val.2 (m i.val.1) from rfl,
       endSum M x (fun e b => signed b (m e)),divOn,Finsupp.finsetSum_apply,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [signed,ite_true,Bool.false_eq_true,ite_false,contribution,Finsupp.sub_apply,Finsupp.single_apply]
  split_ifs <;> ring

theorem divSupport (m : M.Edge → ℤ) : Supports M (divOn M m) := by
  apply supportIff.mpr
  intro x n
  rw [divOn,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro e _
  simp [contribution,show (M.edge e).src ≠ x from fun h => n (h ▸ M.left_mem e),
    show (M.edge e).dst ≠ x from fun h => n (h ▸ M.right_mem e)]

end TropicalRR.Next
