module
public import TropicalRR.Sections

@[expose] public section
noncomputable section
namespace TropicalRR.After026
universe u
variable {X : Type u}

def normal (R : Submodule T (X → T)) (l : Dual R) (u : X → ℝ) : Prop :=
  tropicalize u ∈ R ∧
  (∀ f : R, ∀ a : ℝ, scalar a ≤ l f ↔ ∀ x, scalar (u x + a) ≤ f.val x) ∧
  (∀ f : R, f ≠ 0 → ∃ x, l f = f.val x * scalar (-u x) ∧
    ∀ y, l f ≤ f.val y * scalar (-u y))

end TropicalRR.After026
