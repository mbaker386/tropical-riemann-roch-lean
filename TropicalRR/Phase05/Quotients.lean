module
public import TropicalRR.Tropical

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set
open scoped Classical
universe u v w
variable {X : Type u}

variable {M : Type u} [AddCommMonoid M] [Module T M]
  {N : Type v} [AddCommMonoid N] [Module T N]

theorem hasRepresentative (C : ModuleCon T M) : Function.Surjective (projection C) :=
  fun x => Quotient.exists_rep (s := C.toSetoid) x

theorem compInjective (C : ModuleCon T M) (f g : C.Quotient →ₗ[T] N)
    (h : f.comp (projection C) = g.comp (projection C)) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨m,rfl⟩ := hasRepresentative C x
  exact LinearMap.congr_fun h m

theorem descent (C : ModuleCon T M) (l : M →ₗ[T] N) :
    (∀ a b, C.r a b → l a = l b) ↔
      ∃! f : C.Quotient →ₗ[T] N, f.comp (projection C) = l := by
  constructor
  · intro h
    let f : C.Quotient →ₗ[T] N := {
      toFun := Quotient.lift (s := C.toSetoid) l (fun {a b} => h a b)
      map_add' := by
        intro x y
        obtain ⟨a,rfl⟩ := hasRepresentative C x
        obtain ⟨b,rfl⟩ := hasRepresentative C y
        exact map_add l a b
      map_smul' := by
        intro s x
        obtain ⟨a,rfl⟩ := hasRepresentative C x
        exact map_smul l s a }
    exact ⟨f,rfl,fun g e => compInjective C g f e⟩
  · rintro ⟨f,rfl,_⟩ a b h
    exact congrArg f (Quotient.sound (s := C.toSetoid) h)

theorem presentationUniversal :
  ∀ (F : Type u) [AddCommMonoid F] [Module T F] (R : F → F → Prop)
    (M : Type v) [AddCommMonoid M] [Module T M] (l : F →ₗ[T] M),
    (∀ a b, R a b → l a = l b) ↔
      ∃! f : (generated R).Quotient →ₗ[T] M, f.comp (projection (generated R)) = l := by
  intro F _ _ R M _ _ l
  rw [← descent]
  exact ⟨fun h a b r => r (ModuleCon.ker l.toDistribMulActionHom) h,
    fun h a b r => h a b fun _ c => c a b r⟩

theorem dualDescends (l : Dual M) :
    ∃! f : Dual (separation M).Quotient, f.comp (projection (separation M)) = l := by
  apply (descent _ l).mp
  intro a b h
  exact LinearMap.congr_fun (show Module.Dual.eval T M a = Module.Dual.eval T M b from h) l

theorem separationUniversal :
  ∀ (M : Type u) [AddCommMonoid M] [Module T M],
    let p := projection (separation M)
    IsSeparated (separation M).Quotient ∧ Function.Bijective p.dualMap ∧
    ∀ (N : Type v) [AddCommMonoid N] [Module T N], IsSeparated N →
      ∀ l : M →ₗ[T] N, ∃! k : (separation M).Quotient →ₗ[T] N, k.comp p = l := by
  intro M _ _ p
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro x y e
    obtain ⟨a,rfl⟩ := hasRepresentative (separation M) x
    obtain ⟨b,rfl⟩ := hasRepresentative (separation M) y
    apply Quotient.sound (s := (separation M).toSetoid)
    change Module.Dual.eval T M a = Module.Dual.eval T M b
    apply LinearMap.ext
    intro l
    obtain ⟨f,h,_⟩ := dualDescends l
    change l a = l b
    rw [← h]
    exact LinearMap.congr_fun e f
  · exact fun f g => compInjective _ f g
  · intro l
    obtain ⟨f,h,_⟩ := dualDescends l
    exact ⟨f,h⟩
  · intro N _ _ sep l
    apply (descent _ l).mp
    intro a b h
    apply sep
    apply LinearMap.ext
    intro z
    exact LinearMap.congr_fun (show Module.Dual.eval T M a = Module.Dual.eval T M b from h)
      (z.comp l)

theorem separationImage :
  ∀ (M : Type u) [AddCommMonoid M] [Module T M],
    ∃ φ : (separation M).Quotient ≃ₗ[T] LinearMap.range (Module.Dual.eval T M),
      ∀ m, (φ (projection (separation M) m)).val = Module.Dual.eval T M m := by
  intro M _ _
  let e := Module.Dual.eval T M
  obtain ⟨f,h,_⟩ := (descent (separation M) e.rangeRestrict).mp
    (fun _ _ h => Subtype.ext h)
  have rep (m : M) : (f (projection (separation M) m)).val = e m :=
    congrArg Subtype.val (LinearMap.congr_fun h m)
  refine ⟨LinearEquiv.ofBijective f ⟨?_,?_⟩,rep⟩
  · intro x y hx
    obtain ⟨a,rfl⟩ := hasRepresentative (separation M) x
    obtain ⟨b,rfl⟩ := hasRepresentative (separation M) y
    apply Quotient.sound (s := (separation M).toSetoid)
    change e a = e b
    rw [← rep,← rep,hx]
  · rintro ⟨y,a,rfl⟩
    exact ⟨projection (separation M) a,Subtype.ext (rep a)⟩

end TropicalRR.After026
