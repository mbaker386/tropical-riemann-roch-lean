module
public import TropicalRR.Phase06.Duality
public import TropicalRR.Phase05.Dimension

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

theorem mainTheorem :
  (
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    h0 D = (tau D : ℕ∞) ∧
    (∃ E, MinTest D E ∧ degree E = rank D + 1 ∧ degree E = (tau D : ℤ)) ∧
    (EmptySystem D → h0 D = 0) ∧ (¬EmptySystem D → SampleSize (H0 D) (tau D))) ∧
  (
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X),
    h1 D = h0 (canonical g - D) ∧
    ∃ R : Submodule T (X → T), (↑R : Set (X → T)) = H0 (canonical g - D) ∧
      IsEvaluation R.subtype ∧ IsEvaluation (pointEvaluation D) ∧
      IsEvaluation (doubleEvaluation R) ∧
      ∃ (mul : R →ₗ[T] H1 D →ₗ[T] H1 (canonical g))
        (tr : H1 (canonical g) ≃ₗ[T] T)
        (left : R ≃ₗ[T] Dual (H1 D)) (right : H1 D ≃ₗ[T] Dual R),
        (∀ f x, mul f (pointClass D x) = f.val x • pointClass (canonical g) x) ∧
        (∀ x, tr (pointClass (canonical g) x) = 1) ∧
        (∀ a x, tr.symm a = a • pointClass (canonical g) x) ∧
        (∀ f α, left f α = tr (mul f α) ∧ right α f = tr (mul f α)) ∧
        (∀ f x, pointEvaluation D (left f) x = f.val x) ∧
        (∀ x, right (pointClass D x) = evaluation R x) ∧
        (∀ Λ x, pointEvaluation D (right.dualMap Λ) x = Λ (evaluation R x)) ∧
        (∀ (A : Finset X) (a : X → T) (f : R),
          tr (mul f (∑ x ∈ A, a x • pointClass D x)) = ∑ x ∈ A, a x * f.val x)) := by
  exact ⟨After026.evaluationDimension_eq_rank_add_one,serreDuality⟩

end TropicalRR.After036
