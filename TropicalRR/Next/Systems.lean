module
public import TropicalRR.Next.Calculus
public import TropicalRR.Sections
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open MinTropical

theorem scalarSum (a b : ℝ) : scalar a + scalar b = scalar (min a b) := by
  rw [scalar,scalar,scalar,WithTop.coe_min,trop_min]

theorem scalarProd (a b : ℝ) : scalar a * scalar b = scalar (a+b) := by
  rw [scalar,scalar,scalar,WithTop.coe_add,trop_add]

theorem scalarZero : scalar 0 = 1 := by simp [scalar]

theorem scalarCases (t : T) : t = 0 ∨ ∃ a, t = scalar a := by
  by_cases h : untrop t = ⊤
  · exact .inl (untrop_injective h)
  obtain ⟨a,w⟩ := WithTop.ne_top_iff_exists.mp h
  exact .inr ⟨a,untrop_injective w.symm⟩

variable [MetricSpace X]

theorem linearEquiv (g : IsMetricGraph X) : Equivalence (LinearlyEquivalent (X := X)) := by
  constructor
  · intro D
    obtain ⟨f,_,z⟩ := rationalConst g 0
    exact ⟨f,by rw [z,add_zero]⟩
  · rintro D E ⟨f,h⟩
    obtain ⟨k,_,a⟩ := rationalNeg f
    exact ⟨k,by rw [h,a,add_neg_cancel_right]⟩
  rintro D E F ⟨f,h⟩ ⟨k,q⟩
  obtain ⟨s,_,u⟩ := rationalAdd f k
  exact ⟨s,by rw [q,h,u,add_assoc]⟩

theorem emptyEquiv (D : Divisor X) : EmptySystem D ↔ completeSystem D = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · rintro h E ⟨a,f,rfl⟩
    exact h ⟨f,a⟩
  rintro h ⟨f,a⟩
  exact h _ ⟨a,f,rfl⟩

theorem addSections (D : Divisor X) (s t : X → T) (a : s ∈ H0 D) (b : t ∈ H0 D) :
    s+t ∈ H0 D := by
  rcases a with rfl|⟨f,p,rfl⟩
  · rwa [zero_add]
  rcases b with rfl|⟨g,q,rfl⟩
  · rw [add_zero]; exact .inr ⟨f,p,rfl⟩
  obtain ⟨h,e,l,r,_⟩ := (rationalCalculus f g).2.2.2
  refine .inr ⟨h,?_,?_⟩
  · intro x
    rcases le_total (f.val x) (g.val x) with w|w
    · exact (p x).trans (add_le_add le_rfl (l x w))
    exact (q x).trans (add_le_add le_rfl (r x w))
  funext x
  simp only [e,Pi.add_apply,tropicalize,scalarSum]

theorem shift (D : Divisor X) (f : RationalFunction X) (s : X → T) (h : s ∈ H0 D) :
    (fun x => scalar (f.val x) * s x) ∈ H0 (D - principal f) := by
  rcases h with rfl|⟨g,b,rfl⟩
  · exact .inl (by ext; simp)
  obtain ⟨k,e,p⟩ := rationalAdd f g
  refine .inr ⟨k,?_,?_⟩
  · unfold FiniteSection
    rwa [p,← add_assoc,sub_add_cancel]
  funext x
  simp only [e,tropicalize,Pi.add_apply,scalarProd]

theorem sectionModule (g : IsMetricGraph X) (D : Divisor X) :
    ∃ R : Submodule T (X → T), (↑R : Set (X → T)) = H0 D ∧ IsEvaluation R.subtype := by
  have smul (t : T) (s : X → T) (h : s ∈ H0 D) : t • s ∈ H0 D := by
    rcases scalarCases t with rfl|⟨a,rfl⟩
    · exact .inl (zero_smul _ _)
    obtain ⟨f,e,z⟩ := rationalConst g a
    have k := shift D f s h
    simp only [z,sub_zero,e] at k
    exact k
  let R : Submodule T (X → T) := {
    carrier := H0 D
    zero_mem' := .inl rfl
    add_mem' := fun {s t} => addSections D s t
    smul_mem' := fun t s => smul t s }
  refine ⟨R,rfl,fun _ _ e => Subtype.ext e,?_⟩
  intro s n x
  rcases (show s.val ∈ H0 D from s.property) with e|⟨f,_,q⟩
  · exact (n (Subtype.ext e)).elim
  change s.val x ≠ 0
  rw [← q]
  exact trop_coe_ne_zero _

theorem systems :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
    Equivalence (LinearlyEquivalent (X := X)) ∧
    ∀ D : Divisor X, (EmptySystem D ↔ completeSystem D = ∅) ∧
    (∃ R : Submodule T (X → T), (↑R : Set (X → T)) = H0 D ∧ IsEvaluation R.subtype) ∧
    (∀ f : RationalFunction X, ∀ s, s ∈ H0 D ↔
      (fun x => scalar (-f.val x) * s x) ∈ H0 (D + principal f)) := by
  intro X _ g
  refine ⟨linearEquiv g,fun D => ⟨emptyEquiv D,sectionModule g D,?_⟩⟩
  intro f s
  constructor
  · intro h
    obtain ⟨k,e,p⟩ := rationalNeg f
    have q := shift D k s h
    rwa [e,p,sub_neg_eq_add] at q
  intro h
  have q := shift _ f _ h
  simp only [add_sub_cancel_right,← mul_assoc,scalarProd,add_neg_cancel,scalarZero,one_mul] at q
  exact q

theorem sectionIndependence :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (D : Divisor X) (s : X → T),
    s ∈ H0 D ↔ s = 0 ∨ ∃ (N : Model X) (_ : CutData M N) (m : N.Edge → ℤ) (f : X → ℝ),
      AffineOnModel N f m ∧ s = tropicalize f ∧ Effective (D + divOn N m) := by
  intro X _ M D s
  constructor
  · rintro (rfl|⟨f,h,rfl⟩)
    · exact .inl rfl
    obtain ⟨N,m,H⟩ := f.property
    obtain ⟨P,_,⟨C⟩,⟨B⟩⟩ := commonRefinement M N
    obtain ⟨k,A,_⟩ := refineAffine B H
    exact .inr ⟨P,C,k,f.val,A,rfl,by rw [← principalEq f A]; exact h⟩
  rintro (rfl|⟨N,_,m,f,A,rfl,w⟩)
  · exact .inl rfl
  let k : RationalFunction X := ⟨f,N,m,A⟩
  exact .inr ⟨k,by rw [FiniteSection,principalEq k A]; exact w,rfl⟩

end TropicalRR.Next
