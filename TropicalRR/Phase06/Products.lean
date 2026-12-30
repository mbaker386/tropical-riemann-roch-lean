module
public import TropicalRR.Phase06.Scalar
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {D E F : Divisor X}

theorem timesSection {s f : X → T} (hs : s ∈ H0 E) (hf : f ∈ H0 D) :
    (fun x => s x * f x) ∈ H0 (D + E) := by
  rcases hs with rfl|⟨a,p,rfl⟩
  · exact .inl (by funext; simp)
  rcases hf with rfl|⟨b,q,rfl⟩
  · exact .inl (by funext; simp)
  obtain ⟨k,e,v⟩ := rationalAdd a b
  refine .inr ⟨k,?_,?_⟩
  · change 0 ≤ D + E + principal k
    rw [v,show D + E + (principal a + principal b) =
      (E + principal a) + (D + principal b) by abel]
    exact add_nonneg p q
  funext x
  simp only [e,tropicalize,Pi.add_apply,scalarProd]

theorem degreeZeroProduct {R S P : Submodule T (X → T)}
    (r : (↑R : Set (X → T)) = H0 D) (s : (↑S : Set (X → T)) = H0 E)
    (p : (↑P : Set (X → T)) = H0 (D+E)) :
    ∃ m : S →ₗ[T] R →ₗ[T] P, ∀ u f x, (m u f).val x = u.val x * f.val x := by
  let B (u : S) (f : R) : P := ⟨fun x => u.val x * f.val x,
    p.symm.subset (timesSection (s.subset u.property) (r.subset f.property))⟩
  let L (u : S) : R →ₗ[T] P := {
    toFun := B u
    map_add' := fun f h => Subtype.ext (funext fun x => mul_add (u.val x) (f.val x) (h.val x))
    map_smul' := fun a f => Subtype.ext (funext fun x => mul_left_comm (u.val x) a (f.val x)) }
  refine ⟨{toFun := L
           map_add' := ?_
           map_smul' := ?_},fun _ _ _ => rfl⟩
  · exact fun u v => LinearMap.ext fun f => Subtype.ext (funext fun x =>
      add_mul (u.val x) (v.val x) (f.val x))
  exact fun a u => LinearMap.ext fun f => Subtype.ext (funext fun x =>
    mul_assoc a (u.val x) (f.val x))

theorem descendOnDual (g : IsMetricGraph X) (D F : Divisor X) (p : X → H1 F)
    (h : ∀ l : Dual (H1 F), (fun x => l (p x)) ∈ H0 (canonical g - D)) :
    ∃ k : H1 D →ₗ[T] H1 F, ∀ x, k (pointClass D x) = p x := by
  apply classLift D (separationUniversal.{u,0} (Q F)).1
  intro a b r
  apply testH1 (D := F)
  intro l
  change (l.comp (extend p)) a = (l.comp (extend p)) b
  rw [extendComp]
  exact solutionRelations ((solutionIff g D _).mpr (h l)) a b r

theorem degreeOneProduct (g : IsMetricGraph X) (D E F : Divisor X) (e : D + E = F)
    {S : Submodule T (X → T)} (s : (↑S : Set (X → T)) = H0 E) :
    ∃ m : S →ₗ[T] H1 D →ₗ[T] H1 F, ∀ u x,
      m u (pointClass D x) = u.val x • pointClass F x := by
  have one (u : S) : ∃ k : H1 D →ₗ[T] H1 F, ∀ x,
      k (pointClass D x) = u.val x • pointClass F x := by
    apply descendOnDual g D F (fun x => u.val x • pointClass F x)
    intro l
    have h : pointEvaluation F l ∈ H0 (canonical g - F) :=
      (dualImage g F).subset (mem_range_self l)
    have t := timesSection (s.subset u.property) h
    rw [show canonical g - F + E = canonical g - D by rw [← e]; abel] at t
    simp only [map_smul,smul_eq_mul]
    exact t
  choose B w using one
  refine ⟨{toFun := B
           map_add' := ?_
           map_smul' := ?_},w⟩
  · intro u v
    apply classExt (D := D)
    intro x
    rw [LinearMap.add_apply,w,w,w]
    exact add_smul (u.val x) (v.val x) _
  intro a u
  apply classExt (D := D)
  intro x
  rw [LinearMap.smul_apply,w,w]
  exact mul_smul a (u.val x) _

theorem products :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D E : Divisor X,
    ∃ R S P : Submodule T (X → T), (R : Set (X → T)) = H0 D ∧
      (S : Set (X → T)) = H0 E ∧ (P : Set (X → T)) = H0 (D + E) ∧
    ∃ (m₀ : S →ₗ[T] R →ₗ[T] P) (m₁ : S →ₗ[T] H1 D →ₗ[T] H1 (D + E)),
      (∀ s f x, (m₀ s f).val x = s.val x * f.val x) ∧
      (∀ s x, m₁ s (pointClass D x) = s.val x • pointClass (D+E) x) ∧
      (∀ s l x, pointEvaluation D ((m₁ s).dualMap l) x =
        s.val x * pointEvaluation (D+E) l x) := by
  intro X _ g D E
  obtain ⟨R,r,_⟩ := sectionModule g D
  obtain ⟨S,s,_⟩ := sectionModule g E
  obtain ⟨P,p,_⟩ := sectionModule g (D+E)
  obtain ⟨a,h⟩ := degreeZeroProduct r s p
  obtain ⟨b,k⟩ := degreeOneProduct g D E _ rfl s
  refine ⟨R,S,P,r,s,p,a,b,h,k,?_⟩
  intro u l x
  change l (b u (pointClass D x)) = _
  rw [k,map_smul]
  rfl

end TropicalRR.After036
