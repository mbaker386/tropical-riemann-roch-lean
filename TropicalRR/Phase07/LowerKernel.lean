module
public import TropicalRR.Phase05.Order

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open After026

theorem lowerKernel :
  ∀ {X : Type u} (R : Submodule T (X → T)) (N : Type v) [AddCommMonoid N] [Module T N]
    (f : R →ₗ[T] N), (∀ c : R, (∃ a : T, ∀ x, c.val x = a) → f c = 0) →
    ∀ s : R, (∃ (c : R) (a : T), (∀ x, c.val x = a) ∧ ∀ x, a ≤ s.val x) → f s = 0 := by
  intro Y R N _ _ f h s p
  obtain ⟨c,a,k,b⟩ := p
  have e : c + s = c := Subtype.ext (addsIff.mpr (fun x => (k x).trans_le (b x)))
  have w := congrArg f e
  rwa [map_add,h c ⟨a,k⟩,zero_add] at w

end TropicalRR.After044
