module
public import TropicalRR.Phase05.Simple
public import TropicalRR.Phase05.SampleCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {D E : Divisor X} {f : RationalFunction X}

theorem differenceSection (u : RationalFunction X) (h : FiniteSection D f) :
    ∃ v : RationalFunction X, v.val = f.val - u.val ∧
      D + principal u + principal v = D + principal f ∧ FiniteSection (D + principal u) v := by
  obtain ⟨n,en,pn⟩ := rationalNeg u
  obtain ⟨v,e,p⟩ := rationalAdd f n
  have eq : D + principal u + principal v = D + principal f := by rw [p,pn]; abel
  exact ⟨v,by rw [e,en,sub_eq_add_neg],eq,by rw [FiniteSection,eq]; exact h⟩

theorem flatMinimum (h : FiniteSection E f) {x : X} (off : x ∉ E.support)
    (hx : ∀ y, f.val x ≤ f.val y) :
    principal f x = 0 ∧ ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ z, f.val y ≤ f.val z := by
  obtain ⟨M,v,m,A⟩ := affineAt f x
  obtain ⟨r,p,H⟩ := rays M v
  have linear (i : M.EndAt x) : LinearEdge f.val (arm M i) (outOn M m x i) :=
    (linearOrient _ _ _ _).mpr (A _)
  have nonneg (i : M.EndAt x) : 0 ≤ outOn M m x i := by
    have h : f.val x ≤ f.val ((arm M i).run (arm M i).len) := hx _
    rw [linear i _ (lenDom _),show (arm M i).src = x from i.property] at h
    have w := nonneg_of_mul_nonneg_left (show 0 ≤ (outOn M m x i : ℝ) * (arm M i).len by linarith) (arm M i).pos
    exact_mod_cast w
  have k := divAt M m x
  rw [← principalEq f A] at k
  have ok : 0 ≤ (E+principal f) x := h x
  rw [Finsupp.add_apply,show E x = 0 from not_not.mp (fun e => off (Finsupp.mem_support_iff.mpr e)),
    zero_add] at ok
  have sum : 0 ≤ ∑ i, outOn M m x i := Finset.sum_nonneg (fun i _ => nonneg i)
  refine ⟨by linarith,r,p,?_⟩
  intro y hy
  obtain ⟨i,t,ht,rfl⟩ := (H.2.1 y).mp hy
  have eq : outOn M m x i = 0 :=
    le_antisymm ((Finset.single_le_sum (s := Finset.univ) (f := outOn M m x)
        (fun j _ => nonneg j) (Finset.mem_univ i)).trans (by linarith)) (nonneg i)
  have same := linear i t ⟨ht.1,by linarith [ht.2,H.1 i]⟩
  rw [show (arm M i).src = x from i.property,eq,Int.cast_zero,zero_mul,add_zero] at same
  exact fun u => same.trans_le (hx u)

theorem spreadMinimum (h : FiniteSection E f) {x : X} (off : x ∉ E.support)
    (hx : ∀ y, f.val x ≤ f.val y) {y : X}
    (hy : y ∈ connectedComponentIn (supp E)ᶜ x) : ∀ z, f.val y ≤ f.val z := by
  let U := (supp E)ᶜ
  let S := {t | ∀ z, f.val t ≤ f.val z}
  have c : IsClosed S := closedAll fun z => isClosed_le (ratContinuous f) continuous_const
  have o : IsOpen (U ∩ S) := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨r,p,b⟩ := (flatMinimum h ht.1 ht.2).2
    exact Filter.inter_mem (E.support.finite_toSet.isClosed.isOpen_compl.mem_nhds ht.1)
      (Filter.mem_of_superset (Metric.ball_mem_nhds _ p) (fun z hz => b z hz))
  have w : connectedComponentIn U x ⊆ U ∩ S := by
    apply IsPreconnected.subset_left_of_subset_union o c.isOpen_compl
      (disjoint_compl_right.mono_left inter_subset_right)
      _ ⟨x,mem_connectedComponentIn off,off,hx⟩ isPreconnected_connectedComponentIn
    intro z hz
    by_cases a : z ∈ S
    · exact .inl ⟨connectedComponentIn_subset U x hz,a⟩
    exact .inr a
  exact (w hy).2

theorem missChip (u : RationalFunction X) (h : FiniteSection D f) {x : X}
    (off : x ∉ (D+principal u).support)
    (min : ∀ y, f.val x - u.val x ≤ f.val y - u.val y) : (D+principal f) x = 0 := by
  obtain ⟨v,e,p,hv⟩ := differenceSection u h
  have d := (flatMinimum hv off (by rw [e]; exact min)).1
  rw [← p,Finsupp.add_apply,d,add_zero]
  exact not_not.mp (fun a => off (Finsupp.mem_support_iff.mpr a))

end TropicalRR.After026
