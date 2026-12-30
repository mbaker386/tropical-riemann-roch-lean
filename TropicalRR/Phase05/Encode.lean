module
public import TropicalRR.Phase05.DropFormula
public import TropicalRR.Next.Interpolation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo TropicalRR.Interval I01
variable [MetricSpace X] {M : Model X} {D : Divisor X} {f : RationalFunction X}

def budget (D : Divisor X) : ℕ := (degree (positivePart D)).toNat

omit [MetricSpace X] in
theorem budgetEq (D : Divisor X) : (budget D : ℤ) = degree (positivePart D) :=
  Int.toNat_of_nonneg (positiveDegree D)

theorem padEffective (hf : FiniteSection D f) (S : Supports M D)
    {E : M.Edge → Divisor X} (h : ∀ e, HasPieceDivisor (M.edge e)
      (f.val ∘ (M.edge e).run) (E e)) (u : principal f = ∑ e, E e) (e : M.Edge) :
    Effective (E e + padded (M.edge e) (budget D)) := by
  let c := M.edge e
  let v := f.val ∘ c.run
  have a := edgeSegment M e
  have ne : c.src ≠ c.dst := endsNe M.toCells e
  have pl := onEdge M f e
  have dis := openDisjoint M S e
  have conc := (onOpenEdge D M e dis f).mp (fun x _ => hf x)
  have left : HasOutgoing f.val c (rightVal c.len v 0) := by
    obtain ⟨r,p,_,l,w⟩ := rightAt pl (left_mem_Ico.mpr c.pos)
    refine ⟨r,p,by simpa using l,fun t ht => ?_⟩
    have q := w t ht
    rw [zero_add] at q
    exact q
  have right : HasOutgoing f.val c.flip (leftVal c.len v c.len) := by
    obtain ⟨r,p,_,l,w⟩ := leftAt pl (right_mem_Ioc.mpr c.pos)
    refine ⟨r,p,l,fun t ht => ?_⟩
    rw [flipSrc]
    exact w t ht
  intro x
  change 0 ≤ (E e + padded c (budget D)) x
  rw [Finsupp.add_apply,padded,Finsupp.add_apply,budgetEq]
  by_cases l : x = c.src
  · subst x
    have b := (abs_le.mp (everySlope hf c a _ left)).2
    have k : E e c.src = -rightVal c.len v 0 := by
      rw [Chart.src,coefficient a.1 (h e) (zeroDom c),leftZero]
      simp [v,c]
    rw [k,Finsupp.single_eq_same,Finsupp.single_eq_of_ne ne]
    omega
  by_cases r : x = c.dst
  · subst x
    have b := (abs_le.mp (everySlope hf c.flip (flipSegment a) _ right)).2
    have k : E e c.dst = -leftVal c.len v c.len := by
      rw [Chart.dst,coefficient a.1 (h e) (lenDom c),rightEnd]
      simp [v,c]
    rw [k,Finsupp.single_eq_same,Finsupp.single_eq_of_ne ne.symm]
    omega
  rw [Finsupp.single_eq_of_ne l,Finsupp.single_eq_of_ne r,add_zero,add_zero]
  by_cases hx : x ∈ c.closedArc
  · obtain ⟨t,ht,rfl⟩ := hx
    have ht' : t ∈ c.interior :=
      ⟨lt_of_le_of_ne ht.1 (fun q => l (congrArg c.run q.symm)),
        lt_of_le_of_ne ht.2 (fun q => r (congrArg c.run q))⟩
    have reg := (onOpenEdge D M e dis f).mpr conc _ ⟨t,ht',rfl⟩
    rwa [RegularAt,Finsupp.add_apply,offSupport dis ⟨t,ht',rfl⟩,zero_add,
      outsidePrincipal M f e _ ⟨t,ht',rfl⟩ h u] at reg
  rw [outside (h e) hx]

theorem encodeSection (hf : FiniteSection D f) (S : Supports M D) :
    ∃ t : M.Edge → Fin (2*budget D) → ℝ,
      (∀ e j, t e j ∈ (M.edge e).dom) ∧
      (∀ e s, s ∈ (M.edge e).dom → f.val ((M.edge e).run s) =
        drops (f.val (M.edge e).src) (budget D) (t e) s) ∧
      principal f = ∑ e, slotDiv (M.edge e) (budget D) (t e) := by
  obtain ⟨E,h,u⟩ := onModel M f
  choose t ht v d using fun e => edgeSlots (M.inj e) (h e) _ (padEffective hf S h u e)
  exact ⟨t,ht,v,u.trans (Finset.sum_congr rfl fun i _ => d i)⟩

theorem decodeSection {N : ℕ} (a : M.Edge → ℝ) (t : M.Edge → Fin (2*N) → ℝ)
    (ht : ∀ e j, t e j ∈ (M.edge e).dom) (F : X → ℝ)
    (v : ∀ e s, s ∈ (M.edge e).dom → F ((M.edge e).run s) = drops (a e) N (t e) s) :
    ∃ g : RationalFunction X, g.val = F ∧ principal g = ∑ e, slotDiv (M.edge e) N (t e) := by
  have part (e : M.Edge) : HasPieceDivisor (M.edge e) (F ∘ (M.edge e).run)
      (slotDiv (M.edge e) N (t e)) := by
    obtain ⟨p,m,A,d⟩ := dropsDiv (a e) (t e) (ht e)
    refine ⟨p,m,?_,d⟩
    intro i s hs
    obtain ⟨l,b,r⟩ := bounds p i
    simp only [Function.comp_apply,v e s (Icc_subset_Icc l r hs),
      v e _ ⟨l,b.le.trans r⟩,A i s hs]
  have pl (e) : IntegralPL (M.edge e).len (F ∘ (M.edge e).run) := by
    obtain ⟨p,m,a,_⟩ := part e
    exact ⟨p,m,a⟩
  let g : RationalFunction X := ⟨F,assemble M pl⟩
  obtain ⟨E,h,u⟩ := onModel M g
  exact ⟨g,rfl,u.trans (Finset.sum_congr rfl (fun i _ =>
    (existsUniqueDivisor (M.inj i) (pl i)).unique (h i) (part i)))⟩

end TropicalRR.After026
