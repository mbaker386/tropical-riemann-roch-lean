module
public import TropicalRR.Phase06.TailRaw
public import TropicalRR.Phase06.TailDual

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

theorem tailExample :
  ∃ (W : Type) (_m : MetricSpace W) (h : IsMetricGraph W) (a l : Chart W),
    TailAndCircle a l ∧
    ∀ {Z : Type u} [MetricSpace Z] (g : IsMetricGraph Z) (c : Chart Z), UnitInterval c →
    let D := point c.src
    let E := point a.src
    rank E = 0 ∧ h0 E = 1 ∧ h1 (canonical g - D) = 2 ∧ h1 (canonical h - E) = 1 ∧
    (∀ s ∈ H0 E, ∀ x ∈ l.closedArc, s x = s a.dst) ∧
    (∃ (R : Submodule T (Z → T)) (S : Submodule T (W → T)),
      (R : Set (Z → T)) = H0 D ∧ (S : Set (W → T)) = H0 E ∧
      ∃ φ : R ≃ₗ[T] S, ∀ f, (∀ t ∈ c.dom, (φ f).val (a.run t) = f.val (c.run t)) ∧
        ∀ x ∈ l.closedArc, (φ f).val x = f.val c.dst) ∧
    ∃ ψ : H1 (canonical h - E) ≃ₗ[T] H1 (canonical g - D),
      (∀ t ∈ c.dom, ψ (pointClass (canonical h - E) (a.run t)) =
        pointClass (canonical g - D) (c.run t)) ∧
      ∀ x ∈ l.closedArc, ψ (pointClass (canonical h - E) x) = pointClass (canonical g - D) c.dst := by
  obtain ⟨W,m,h,a,l,q⟩ := concreteTail
  exact ⟨W,m,h,a,l,q,fun g c p => lollipop g h c a l p q⟩

end TropicalRR.After036
