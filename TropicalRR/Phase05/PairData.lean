module
public import TropicalRR.Sections
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section
noncomputable section
namespace TropicalRR.After026
universe u
variable {X : Type u}

def integrate (D : Divisor X) (h : X → ℝ) : ℝ := D.sum fun x n => (n : ℝ) * h x

end TropicalRR.After026
