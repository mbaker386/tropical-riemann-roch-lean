module
public import TropicalRR.Sections
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set
open scoped UniformConvergence Classical
universe u v
variable {X : Type u} [MetricSpace X]

def subTest (D E : Divisor X) (M : Submodule T (X → T)) : Prop :=
  Effective E ∧ ¬ ∃ f : RationalFunction X, FiniteSection D f ∧
    tropicalize f.val ∈ M ∧ E ≤ D + principal f

def bnPlusOne (D : Divisor X) (M : Submodule T (X → T)) : ℕ∞ :=
  sInf {a : ℕ∞ | ∃ (E : Divisor X) (k : ℕ),
    subTest D E M ∧ degree E = (k : ℤ) ∧ a = k}

def independent {k : ℕ} (f : Fin k → X → ℝ) : Prop :=
  ∀ a : Fin k → ℝ, ∃ x i, ∀ j, i ≠ j → f i x + a i < f j x + a j

def independenceRank (M : Submodule T (X → T)) : ℕ∞ :=
  sSup {a : ℕ∞ | ∃ (k : ℕ) (f : Fin k → X → ℝ),
    (∀ i, tropicalize (f i) ∈ M) ∧ independent f ∧ a = k}

def finitePart (M : Submodule T (X → T)) : Set (X →ᵤ ℝ) :=
  {f | tropicalize (UniformFun.toFun f) ∈ M}

end TropicalRR.After026
