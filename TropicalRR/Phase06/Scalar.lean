module
public import TropicalRR.Phase06.Secant
public import TropicalRR.Phase06.StarInterpolation

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {D : Divisor X}

theorem solutionIff (g : IsMetricGraph X) (D : Divisor X) (w : X → T) :
    ScalarSolution D w ↔ w ∈ H0 (canonical g - D) := by
  constructor
  · intro h
    by_cases z : w = 0
    · exact .inl z
    choose f e using fun x => (scalarCases (w x)).resolve_left (everywhere g h z x)
    have v : w = tropicalize f := funext e
    rw [v] at h ⊢
    exact allMatch g _ f (finiteMatch g h)
  rintro (rfl|⟨f,h,rfl⟩)
  · exact (scalarImage g D _).mp ⟨0,map_zero _⟩
  exact finiteSolution g h

theorem dualImage (g : IsMetricGraph X) (D : Divisor X) :
    range (pointEvaluation D) = H0 (canonical g - D) :=
  Set.ext fun w => (scalarImage g D w).trans (solutionIff g D w)

theorem pointEquiv (g : IsMetricGraph X) {R : Submodule T (X → T)}
    (e : (↑R : Set (X → T)) = H0 (canonical g - D)) :
    ∃ F : Dual (H1 D) ≃ₗ[T] R, ∀ l x, (F l).val x = l (pointClass D x) := by
  have r : range (pointEvaluation D) = ↑R := (dualImage g D).trans e.symm
  let k := (pointEvaluation D).codRestrict R (fun l =>
    show pointEvaluation D l ∈ (R : Set (X → T)) from r ▸ mem_range_self l)
  have b : Function.Bijective k := by
    refine ⟨fun _ _ h => pointInjective D (congrArg Subtype.val h),?_⟩
    intro s
    obtain ⟨l,h⟩ := (show s.val ∈ range (pointEvaluation D) from r.symm ▸ s.property)
    exact ⟨l,Subtype.ext h⟩
  exact ⟨LinearEquiv.ofBijective k b,fun _ _ => rfl⟩

theorem scalarStarEquiv :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X),
    IsEvaluation (pointEvaluation D) ∧
    (∀ u : X → T, u ∈ range (pointEvaluation D) ↔ ScalarSolution D u) ∧
    ∃ R : Submodule T (X → T), (↑R : Set (X → T)) = H0 (canonical g - D) ∧
      ∃ e : Dual (H1 D) ≃ₗ[T] R, ∀ form x, (e form).val x = form (pointClass D x) := by
  intro X _ g D
  obtain ⟨R,e,_⟩ := sectionModule g (canonical g - D)
  exact ⟨(pointSolutions g D).1,scalarImage g D,R,e,pointEquiv g e⟩

end TropicalRR.After036
