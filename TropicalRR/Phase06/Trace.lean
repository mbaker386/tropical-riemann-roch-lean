module
public import TropicalRR.Phase06.Products
public import TropicalRR.Phase05.Unit

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X]

theorem canonicalPoint (g : IsMetricGraph X) (x y : X) :
    pointClass (canonical g) x = pointClass (canonical g) y := by
  apply testH1 (D := canonical g)
  intro l
  have h := (dualImage g (canonical g)).subset (mem_range_self l)
  rw [sub_self] at h
  change pointEvaluation (canonical g) l x = pointEvaluation (canonical g) l y
  rcases h with z|⟨k,p,e⟩
  · rw [z]
    rfl
  obtain ⟨a,c⟩ := (zeroFinite k).mp p
  simp only [← e,tropicalize,c]

theorem traceForm (g : IsMetricGraph X) :
    ∃ l : Dual (H1 (canonical g)), ∀ x, l (pointClass (canonical g) x) = 1 := by
  have h : (fun _ : X => (1 : T)) ∈ range (pointEvaluation (canonical g)) := by
    rw [dualImage g,sub_self]
    obtain ⟨f,c,z⟩ := rationalConst g 0
    exact .inr ⟨f,(zeroFinite f).mpr ⟨0,c⟩,funext fun x =>
      (congrArg scalar (c x)).trans scalarZero⟩
  obtain ⟨l,e⟩ := h
  exact ⟨l,congrFun e⟩

theorem traceEquiv (g : IsMetricGraph X) :
    ∃ t : H1 (canonical g) ≃ₗ[T] T,
      (∀ x, t (pointClass (canonical g) x) = 1) ∧
      ∀ a x, t.symm a = a • pointClass (canonical g) x := by
  obtain ⟨l,h⟩ := traceForm g
  obtain ⟨q⟩ := graphPoint g
  let k : T →ₗ[T] H1 (canonical g) := {
    toFun a := a • pointClass (canonical g) q
    map_add' := fun _ _ => add_smul _ _ _
    map_smul' := fun _ _ => mul_smul _ _ _ }
  have e : k.comp l = LinearMap.id := by
    apply classExt (D := canonical g)
    intro x
    rw [LinearMap.comp_apply,h,LinearMap.id_apply]
    exact (one_smul _ _).trans (canonicalPoint g q x)
  have inv (a : T) (x : X) : l (a • pointClass (canonical g) x) = a := by
    rw [map_smul,h,smul_eq_mul,mul_one]
  have b : Function.Bijective l :=
    ⟨Function.LeftInverse.injective (g := k) (fun x => LinearMap.congr_fun e x),
      fun a => ⟨_,inv a q⟩⟩
  let t := LinearEquiv.ofBijective l b
  refine ⟨t,h,fun a x => t.injective ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  exact (inv a x).symm

theorem traceResidue :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X)
    (R : Submodule T (X → T)), (↑R : Set (X → T)) = H0 (canonical g - D) →
    ∃ (mul : R →ₗ[T] H1 D →ₗ[T] H1 (canonical g))
      (tr : H1 (canonical g) ≃ₗ[T] T),
      (∀ f x, mul f (pointClass D x) = f.val x • pointClass (canonical g) x) ∧
      (∀ x y, pointClass (canonical g) x = pointClass (canonical g) y) ∧
      (∀ x, tr (pointClass (canonical g) x) = 1) ∧
      (∀ a x, tr.symm a = a • pointClass (canonical g) x) ∧
      (∀ f x, tr (mul f (pointClass D x)) = f.val x) ∧
      (∀ (A : Finset X) (a : X → T) (f : R),
        tr (mul f (∑ x ∈ A, a x • pointClass D x)) = ∑ x ∈ A, a x * f.val x) ∧
      (∀ f, tr (mul f 0) = 0) := by
  intro X _ g D R r
  obtain ⟨m,h⟩ := degreeOneProduct g D _ (canonical g) (by rw [add_comm,sub_add_cancel]) r
  obtain ⟨t,a,b⟩ := traceEquiv g
  have single (f : R) (x : X) : t (m f (pointClass D x)) = f.val x := by
    rw [h,map_smul,a,smul_eq_mul,mul_one]
  refine ⟨m,t,h,canonicalPoint g,a,b,single,?_,fun _ => by rw [map_zero,map_zero]⟩
  intro A u f
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,map_smul,single,smul_eq_mul]

end TropicalRR.After036
