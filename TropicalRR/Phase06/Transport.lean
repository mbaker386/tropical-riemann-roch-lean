module
public import TropicalRR.Phase06.PushStars

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable {Y : Type v} [MetricSpace X] [MetricSpace Y] {D : Divisor X} {E : Divisor Y}

theorem separatedPush (φ : X ≃ᵢ Y) (F : Q D →ₗ[T] Q E)
    (h : ∀ x, F (rawPoint D x) = rawPoint E (φ x)) :
    ∃ k : H1 D →ₗ[T] H1 E, ∀ x, k (pointClass D x) = pointClass E (φ x) := by
  let p := projection (separation (Q E))
  obtain ⟨k,e,_⟩ := (separationUniversal (Q D)).2.2 (H1 E)
    (separationUniversal.{v,0} (Q E)).1 (p.comp F)
  exact ⟨k,fun x => (LinearMap.congr_fun e (rawPoint D x)).trans (congrArg p (h x))⟩

theorem transport :
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] (g : IsMetricGraph X)
    (φ : X ≃ᵢ Y), ∃ h : IsMetricGraph Y,
      genus g = genus h ∧ transportDivisor φ (canonical g) = canonical h ∧
      (∀ f : RationalFunction X, ∃ k : RationalFunction Y,
        k.val = f.val ∘ φ.symm ∧ principal k = transportDivisor φ (principal f)) ∧
      ∀ D : Divisor X, let E := transportDivisor φ D
        (∀ s, s ∈ H0 D ↔ s ∘ φ.symm ∈ H0 E) ∧
        (∃ F : Q D ≃ₗ[T] Q E, ∀ x, F (rawPoint D x) = rawPoint E (φ x)) ∧
        (∃ F : H1 D ≃ₗ[T] H1 E, ∀ x, F (pointClass D x) = pointClass E (φ x)) := by
  intro X Y _ _ g φ
  obtain ⟨h,a,b,c,u⟩ := geometricTransport g φ
  refine ⟨h,a,b,c,?_⟩
  intro D E
  obtain ⟨F,p⟩ := moveRaw φ (moved φ D)
  have d (y : Y) : D (φ.symm y) = E y := by
    obtain ⟨x,rfl⟩ := φ.surjective y
    rw [φ.symm_apply_apply]
    exact (moved φ D x).symm
  obtain ⟨G,q⟩ := moveRaw φ.symm d
  have GF : G.comp F = LinearMap.id := by
    apply rawExt (D := D)
    intro x
    rw [LinearMap.comp_apply,p,q,φ.symm_apply_apply,LinearMap.id_apply]
  have FG : F.comp G = LinearMap.id := by
    apply rawExt (D := E)
    intro x
    rw [LinearMap.comp_apply,q,p,φ.apply_symm_apply,LinearMap.id_apply]
  let A : Q D ≃ₗ[T] Q E := {
    toLinearMap := F
    invFun := G
    left_inv := fun x => LinearMap.congr_fun GF x
    right_inv := fun x => LinearMap.congr_fun FG x }
  obtain ⟨L,l⟩ := separatedPush φ F p
  obtain ⟨R,r⟩ := separatedPush φ.symm G q
  have RL : R.comp L = LinearMap.id := by
    apply classExt (D := D)
    intro x
    rw [LinearMap.comp_apply,l,r,φ.symm_apply_apply,LinearMap.id_apply]
  have LR : L.comp R = LinearMap.id := by
    apply classExt (D := E)
    intro x
    rw [LinearMap.comp_apply,r,l,φ.apply_symm_apply,LinearMap.id_apply]
  let B : H1 D ≃ₗ[T] H1 E := {
    toLinearMap := L
    invFun := R
    left_inv := fun x => LinearMap.congr_fun RL x
    right_inv := fun x => LinearMap.congr_fun LR x }
  exact ⟨u D,⟨A,p⟩,⟨B,l⟩⟩

end TropicalRR.After036
