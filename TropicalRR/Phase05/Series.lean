module
public import TropicalRR.Phase05.Box
public import TropicalRR.Phase05.DegreeSeries
public import TropicalRR.Phase05.SeriesUpper

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open scoped UniformConvergence
variable [MetricSpace X] {D : Divisor X} {M : Submodule T (X → T)}

theorem fgCompact (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D) (n : M ≠ ⊥)
    (fg : M.FG) (q : X) : IsCompact (normalized D M q) := by
  obtain ⟨A,⟨s,a⟩,v,m,z,rep⟩ := normGenerators sub n fg q
  let _ : Nonempty ↥A := ⟨⟨s,a⟩⟩
  obtain ⟨B,b,h⟩ := uniformOscillation g D
  have bd {u : X → ℝ} (mem : tropicalize u ∈ M) (zero : u q = 0) (x : X) :
      |u x| < B := by
    obtain ⟨f,p,rfl⟩ := realSection g sub mem
    simpa only [zero,sub_zero] using h f p x q
  have eq : normalized D M q =
      range (boxImage v B) ∩ {u : X →ᵤ ℝ | UniformFun.toFun u q = 0} := by
    ext u
    rw [normIff g sub]
    constructor
    · rintro ⟨w,y⟩
      obtain ⟨c,t⟩ := rep _ w
      exact ⟨inBox v B b (bd w y) (fun i => bd (m i) (z i)) y z t,y⟩
    rintro ⟨⟨c,rfl⟩,y⟩
    refine ⟨?_,y⟩
    rw [boxSum]
    exact sumSections _ (fun i => M.smul_mem _ (m i))
  rw [eq]
  exact (isCompact_range (boxContinuous v B)).inter_right
    (isClosed_eq (valueContinuous q) continuous_const)

theorem centerClosed (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D) {q : X}
    (cp : IsCompact (normalized D M q)) : IsClosed (finitePart M) := by
  have eq : finitePart M = center q ⁻¹' normalized D M q := by
    ext u
    rw [mem_preimage,normIff g sub]
    let f := UniformFun.toFun u
    change tropicalize f ∈ M ↔
      tropicalize (fun x => f x - f q) ∈ M ∧ f q - f q = 0
    refine ⟨fun h => ⟨minusMem h _,sub_self _⟩,fun h => ?_⟩
    simpa only [sub_add_cancel] using plusMem h.1 (f q)
  rw [eq]
  exact cp.isClosed.preimage (centerCont q)

theorem series :
  ∀ {Y : Type u} [MetricSpace Y], IsMetricGraph Y → ∀ (D : Divisor Y)
    (M : Submodule T (Y → T)), (↑M : Set (Y → T)) ⊆ H0 D → M ≠ ⊥ →
    bnPlusOne D M ≤ evaluationDimension (↑M : Set (Y → T)) ∧ evaluationDimension (↑M : Set (Y → T)) ≤ independenceRank M ∧
    (IsClosed (finitePart M) → bnPlusOne D M = evaluationDimension (↑M : Set (Y → T))) ∧
    (M.FG → IsClosed (finitePart M)) := by
  intro Y _ g D M sub n
  obtain ⟨q⟩ := graphPoint g
  exact ⟨(sampleLowerBound g D M sub).2,seriesUpper g sub n,
    fun c => compactSeries g sub n ⟨q,closedNorm g sub c q⟩,
    fun h => centerClosed g sub (fgCompact g sub n h q)⟩

end TropicalRR.After026
