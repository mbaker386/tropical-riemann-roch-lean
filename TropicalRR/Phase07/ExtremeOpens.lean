module
public import TropicalRR.Phase07.OpenMaps

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open After026 After036

theorem separationEquiv {M : Type u} [AddCommMonoid M] [Module T M]
    {N : Type v} [AddCommMonoid N] [Module T N] (e : M ≃ₗ[T] N) :
    ∃ k : (separation M).Quotient ≃ₗ[T] (separation N).Quotient,
      ∀ x, k (projection (separation M) x) = projection (separation N) (e x) := by
  obtain ⟨k,r⟩ := sepMap e.toLinearMap
  obtain ⟨j,s⟩ := sepMap e.symm.toLinearMap
  have l : Function.LeftInverse j k := by
    intro y
    obtain ⟨x,rfl⟩ := hasRepresentative (separation M) y
    rw [r,s,LinearEquiv.coe_coe,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  have u : Function.RightInverse j k := by
    intro y
    obtain ⟨x,rfl⟩ := hasRepresentative (separation N) y
    rw [s,r,LinearEquiv.coe_coe,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  exact ⟨LinearEquiv.ofBijective k ⟨l.injective,u.surjective⟩,r⟩

theorem wholeOpen :
  ∀ {X : Type u} [MetricSpace X] (D : Divisor X),
    let U : Domain X := ⟨univ,isOpen_univ⟩
    ∃ (a : OpenQ D U ≃ₗ[T] Q D) (b : OpenH1 D U ≃ₗ[T] H1 D),
      (∀ x : U.val, a (openPoint D U x) = rawPoint D x.val) ∧
      (∀ p, b (projection (separation (OpenQ D U)) p) = projection (separation (Q D)) (a p)) ∧
      (∀ x : U.val, b (projection (separation (OpenQ D U)) (openPoint D U x)) =
        pointClass D x.val) := by
  intro Y _ D U
  let a : U.val → Y := Subtype.val
  let b : Y → U.val := fun y => ⟨y,mem_univ _⟩
  have back (x : Free Y) : relabel a (relabel b x) = x := by
    have e : (relabel a).comp (relabel b) = LinearMap.id := by
      apply freeExt
      intro y
      rw [LinearMap.comp_apply,labelGen,labelGen]
      rfl
    exact LinearMap.congr_fun e x
  have forward (x : Free U.val) : relabel b (relabel a x) = x := by
    have e : (relabel b).comp (relabel a) = LinearMap.id := by
      apply freeExt
      intro y
      rw [LinearMap.comp_apply,labelGen,labelGen]
      rfl
    exact LinearMap.congr_fun e x
  have erase (x y : Free U.val) (e : openPair D U x y) :
      starPair D (relabel a x) (relabel a y) := by
    obtain ⟨S,n,_,h,p,q⟩ := e
    exact ⟨S,n,h,p,q⟩
  have insert (x y : Free Y) (e : starPair D x y) :
      openPair D U (relabel b x) (relabel b y) := by
    obtain ⟨S,n,h,rfl,rfl⟩ := e
    exact ⟨S,n,subset_univ _,h,back _,back _⟩
  obtain ⟨f,r⟩ := quotientMap (relabel a) erase
  obtain ⟨j,s⟩ := quotientMap (relabel b) insert
  have l : Function.LeftInverse j f := by
    intro y
    obtain ⟨x,rfl⟩ := hasRepresentative (generated (openPair D U)) y
    rw [r,s,forward]
  have u : Function.RightInverse j f := by
    intro y
    obtain ⟨x,rfl⟩ := hasRepresentative (generated (starPair D)) y
    rw [s,r,back]
  let A : OpenQ D U ≃ₗ[T] Q D := LinearEquiv.ofBijective f ⟨l.injective,u.surjective⟩
  have point (x : U.val) : A (openPoint D U x) = rawPoint D x.val :=
    (r (generator x)).trans (congrArg (projection (starCon D)) (labelGen a x))
  obtain ⟨B,eq⟩ := separationEquiv A
  exact ⟨A,B,point,eq,fun x => (eq _).trans (congrArg (projection (separation (Q D))) (point x))⟩

theorem emptyOpen :
  ∀ {X : Type u} [MetricSpace X] (D : Divisor X),
    let U : Domain X := ⟨∅,isOpen_empty⟩
    Subsingleton (OpenQ D U) ∧ Subsingleton (OpenH1 D U) := by
  intro Y _ D U
  have s : Subsingleton (Free U.val) := by
    refine ⟨fun x y => ?_⟩
    ext i
    exact (show False from i.property).elim
  have raw := (hasRepresentative (generated (openPair D U))).subsingleton
  exact ⟨raw,(hasRepresentative (separation (OpenQ D U))).subsingleton⟩

end TropicalRR.After044
