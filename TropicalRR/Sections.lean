module
public import TropicalRR.Tropical
public import TropicalRR.Divisors
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

@[expose] public section
noncomputable section
namespace TropicalRR
open scoped UniformConvergence
universe u v
variable {X : Type u}

def tropicalize (f : X → ℝ) : X → T := fun x => scalar (f x)
def evaluation (S : Submodule T (X → T)) (x : X) : Dual S :=
  (LinearMap.proj x).comp S.subtype
def doubleEvaluation (S : Submodule T (X → T)) : Dual (Dual S) →ₗ[T] (X → T) :=
  LinearMap.pi (fun x => Module.Dual.eval T (Dual S) (evaluation S x))

variable [MetricSpace X]

/-- Exact membership, before undertaking closure under minimum. -/
def H0 (D : Divisor X) : Set (X → T) :=
  {s | s = 0 ∨ ∃ f : RationalFunction X, FiniteSection D f ∧ tropicalize f.val = s}

def h0 (D : Divisor X) : ℕ∞ := evaluationDimension (H0 D)

def normalized (D : Divisor X) (S : Set (X → T)) (q : X) : Set (X →ᵤ ℝ) :=
  {u | ∃ f : RationalFunction X, FiniteSection D f ∧ tropicalize f.val ∈ S ∧
       f.val q = 0 ∧ UniformFun.ofFun f.val = u}

def requests {I : Type v} [Fintype I] (p : I ↪ X) (m : I → ℕ) : Divisor X :=
  ∑ i, Finsupp.single (p i) (m i : ℤ)

end TropicalRR
