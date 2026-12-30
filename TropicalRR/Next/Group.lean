module
public import TropicalRR.Next.Principal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X]

theorem joint (f g : RationalFunction X) :
    ∃ M : Model X, ∃ m n, AffineOnModel M f.val m ∧ AffineOnModel M g.val n := by
  obtain ⟨A,m,a⟩ := f.property
  obtain ⟨B,n,b⟩ := g.property
  obtain ⟨P,_,⟨C⟩,⟨D⟩⟩ := commonRefinement A B
  obtain ⟨p,u,_⟩ := refineAffine C a
  obtain ⟨q,v,_⟩ := refineAffine D b
  exact ⟨P,p,q,u,v⟩

theorem rationalAdd (f g : RationalFunction X) :
    ∃ h : RationalFunction X, h.val = f.val + g.val ∧ principal h = principal f + principal g := by
  obtain ⟨M,m,n,a,b⟩ := joint f g
  have e : AffineOnModel M (f.val + g.val) (m+n) := by
    intro i s hs
    simp only [Pi.add_apply,a i s hs,b i s hs,Int.cast_add]
    ring
  let h : RationalFunction X := ⟨_,M,_,e⟩
  refine ⟨h,rfl,?_⟩
  rw [principalEq h e,principalEq f a,principalEq g b,divOn,divOn,divOn,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [contribution,Pi.add_apply,Finsupp.single_add]
  abel

theorem rationalNeg (f : RationalFunction X) :
    ∃ h : RationalFunction X, h.val = -f.val ∧ principal h = -principal f := by
  obtain ⟨M,m,a⟩ := f.property
  have e : AffineOnModel M (-f.val) (-m) := by
    intro i s hs
    simp only [Pi.neg_apply,a i s hs,Int.cast_neg]
    ring
  let h : RationalFunction X := ⟨_,M,_,e⟩
  refine ⟨h,rfl,?_⟩
  rw [principalEq h e,principalEq f a,divOn,divOn,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [contribution,Pi.neg_apply,Finsupp.single_neg]
  abel

theorem constantDiv (f : RationalFunction X) (a : ℝ) (h : ∀ x, f.val x = a) :
    principal f = 0 := by
  obtain ⟨M,_,_⟩ := f.property
  have k : AffineOnModel M f.val 0 := by intro e s _; simp [h]
  rw [principalEq f k]
  simp [divOn,contribution]

theorem rationalConst (g : IsMetricGraph X) (a : ℝ) :
    ∃ f : RationalFunction X, (∀ x, f.val x = a) ∧ principal f = 0 := by
  obtain ⟨M⟩ := g
  have k : AffineOnModel M (fun _ => a) 0 := by intro e s _; simp
  let f : RationalFunction X := ⟨_,M,_,k⟩
  exact ⟨f,fun _ => rfl,constantDiv f a (fun _ => rfl)⟩

end TropicalRR.Next
