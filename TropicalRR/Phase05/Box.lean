module
public import TropicalRR.Phase05.Generators
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Filter
open scoped UniformConvergence Topology

variable {I : Type v} [Fintype I] [Nonempty I] (v : I → X → ℝ) (B : ℝ)

def boxImage (a : I → Icc (0 : ℝ) (2*B+1)) : X →ᵤ ℝ :=
  UniformFun.ofFun (envelope (fun i x => v i x + (a i).val))

theorem boxSum (a : I → Icc (0 : ℝ) (2*B+1)) :
    tropicalize (UniformFun.toFun (boxImage v B a)) =
      ∑ i, scalar (a i).val • tropicalize (v i) := by
  simp only [plusReal]
  exact envelopeSum (fun i x => v i x + (a i).val)

theorem boxContinuous : Continuous (boxImage v B) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply UniformFun.tendsto_iff_tendstoUniformly.mpr
  rw [Metric.tendstoUniformly_iff]
  intro ε e
  have sm : ∀ᶠ b in 𝓝 a, ∀ i, |(a i).val - (b i).val| < ε := by
    rw [eventually_all]
    intro i
    have c : Continuous (fun b : I → Icc (0:ℝ) (2*B+1) => |(a i).val - (b i).val|) := by
      fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds
      (by simpa using e : |(a i).val - (a i).val| < ε))
  refine sm.mono (fun b h x => ?_)
  rw [Real.dist_eq,abs_lt]
  let r := fun i => v i x + (a i).val
  let s := fun i => v i x + (b i).val
  change -ε < minValue r - minValue s ∧ minValue r - minValue s < ε
  constructor
  · obtain ⟨i,hi⟩ := minAttained r
    rw [hi]
    have w := minBelow s i
    dsimp [r,s] at *
    linarith [(abs_lt.mp (h i)).1]
  · obtain ⟨i,hi⟩ := minAttained s
    rw [hi]
    have w := minBelow r i
    dsimp [r,s] at *
    linarith [(abs_lt.mp (h i)).2]

theorem inBox {q : X} {f : X → ℝ} {c : I → T}
    (b : 0 < B) (fv : ∀ x, |f x| < B) (vv : ∀ i x, |v i x| < B)
    (fz : f q = 0) (vz : ∀ i, v i q = 0)
    (e : ∑ i, c i • tropicalize (v i) = tropicalize f) :
    UniformFun.ofFun f ∈ range (boxImage v B) := by
  have w (i) : tropicalize f ≤ c i • tropicalize (v i) :=
    e.ge.trans (leastSum (fun j => c j • tropicalize (v j)) i)
  choose a u l using fun i => capOne b fv (vv i) fz (vz i) (c i) (w i)
  refine ⟨a,UniformFun.toFun.injective (tropInj ?_)⟩
  rw [boxSum]
  change _ = tropicalize f
  apply le_antisymm
  · rw [← e]
    intro x
    apply sumAbove
    intro i
    exact ((leastSum (fun j => scalar (a j).val • tropicalize (v j)) i).trans (l i)) x
  intro x
  exact sumAbove _ x _ (fun i => u i x)

end TropicalRR.After026
