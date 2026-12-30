module
public import TropicalRR.Phase06.Duality
public import TropicalRR.Phase05.Translate
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X]

theorem forwardShift (g : IsMetricGraph X) (D E : Divisor X) (f : RationalFunction X)
    (e : D + principal f = E) :
    ∃ k : H1 D →ₗ[T] H1 E, ∀ x, k (pointClass D x) = scalar (-f.val x) • pointClass E x := by
  apply descendOnDual g D E (fun x => scalar (-f.val x) • pointClass E x)
  intro l
  have p := (((systems g).2 (canonical g - E)).2.2 f _).mp
    ((dualImage g E).subset (mem_range_self l))
  rw [show canonical g - E + principal f = canonical g - D by rw [← e]; abel] at p
  simp only [map_smul,smul_eq_mul]
  exact p

theorem translateResidues :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ (D : Divisor X)
    (f : RationalFunction X), let E := D + principal f
    ∃ F : H1 D ≃ₗ[T] H1 E,
      (∀ x, F (pointClass D x) = scalar (-f.val x) • pointClass E x) ∧
      (∀ x, F.symm (pointClass E x) = scalar (f.val x) • pointClass D x) ∧
      ∀ L : Dual (H1 D), ∃ L' : Dual (H1 E),
        (∀ x, pointEvaluation E L' x = scalar (f.val x) * pointEvaluation D L x) ∧
        ∀ a, L' (F a) = L a := by
  intro X _ g D f E
  obtain ⟨u,a⟩ := forwardShift g D E f rfl
  obtain ⟨k,r,s⟩ := rationalNeg f
  obtain ⟨v,b⟩ := forwardShift g E D k (by rw [s]; unfold E; abel)
  simp only [r,Pi.neg_apply,neg_neg] at b
  have one : v.comp u = LinearMap.id := by
    apply classExt (D := D)
    intro x
    rw [LinearMap.comp_apply,a,map_smul,b,smul_smul,scalarProd,neg_add_cancel,
      scalarZero,one_smul,LinearMap.id_apply]
  have two : u.comp v = LinearMap.id := by
    apply classExt (D := E)
    intro x
    rw [LinearMap.comp_apply,b,map_smul,a,smul_smul,scalarProd,add_neg_cancel,
      scalarZero,one_smul,LinearMap.id_apply]
  let F : H1 D ≃ₗ[T] H1 E := {
    toLinearMap := u
    invFun := v
    left_inv := fun x => LinearMap.congr_fun one x
    right_inv := fun x => LinearMap.congr_fun two x }
  refine ⟨F,a,b,fun L => ⟨L.comp v,?_,?_⟩⟩
  · intro x
    change L (v (pointClass E x)) = _
    rw [b,map_smul]
    rfl
  intro y
  exact congrArg L (LinearMap.congr_fun one y)

theorem translate :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X)
    (f : RationalFunction X),
    let D' := D + principal f
    h0 D = h0 D' ∧ h1 D = h1 D' ∧
    (∃ φ : H1 D ≃ₗ[T] H1 D', ∀ x, φ (pointClass D x) =
      scalar (-f.val x) • pointClass D' x) ∧
    (∀ s ∈ H0 (canonical g - D), (fun x => scalar (f.val x) * s x) ∈ H0 (canonical g - D') ∧
      ∀ x (a : T), (scalar (-f.val x) * a) * (scalar (f.val x) * s x) = a * s x) := by
  intro X _ g D f E
  obtain ⟨F,a,b,_⟩ := translateResidues g D f
  refine ⟨translateH0 g D f,?_,⟨F,a⟩,?_⟩
  · refine evaluationInvariant (pointEvaluation D) (pointEvaluation E) F.symm.dualMap
      (pointSolutions g D).1 (pointSolutions g E).1 ⟨f.val,?_⟩
    intro l x
    change l (F.symm (pointClass E x)) = _
    rw [b,map_smul]
    rfl
  intro s h
  refine ⟨?_,fun x t => ?_⟩
  · rw [show canonical g - E = canonical g - D - principal f by unfold E; abel]
    exact shift _ _ _ h
  rw [mul_mul_mul_comm,scalarProd,neg_add_cancel,scalarZero,one_mul]

end TropicalRR.After036
