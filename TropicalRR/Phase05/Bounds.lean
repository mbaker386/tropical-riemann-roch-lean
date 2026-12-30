module
public import TropicalRR.Phase05.VertexForms
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open scoped UniformConvergence
variable {M : Submodule T (X → T)} {I : Type v} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem atZero (p : I → X) (a : I → ℝ) (s : M) :
    1 ≤ sampleForm M p a s ↔ ∀ i, scalar (a i) ≤ s.val (p i) := by
  rw [← scalarZero,sampleThreshold]
  simp only [add_zero]

theorem normalBounds (p : I → X) (a : I → ℝ) {u : X → ℝ}
    (h : normal M (sampleForm M p a) u) :
    (∀ i, a i ≤ u (p i)) ∧ (∃ i, a i = u (p i)) ∧
      ∀ f ∈ M, (∀ i, scalar (a i) ≤ f (p i)) → tropicalize u ≤ f := by
  obtain ⟨i,w⟩ := finiteMinimum (fun j => u (p j) - a j)
  have e := normalUnit h (p i)
  refine ⟨fun j => scalarLe.mp ((atZero p a _).mp e.ge j),⟨i,?_⟩,?_⟩
  · have eq := sampleAt M p a ⟨_,h.1⟩ u rfl i w
    rw [e,← scalarZero] at eq
    exact (sub_eq_zero.mp (scalarInj eq.symm)).symm
  intro f hf b x
  have r := (atZero p a (⟨f,hf⟩ : M)).mpr b
  rw [← scalarZero] at r
  have k := (h.2.1 _ _).mp r x
  rw [add_zero] at k
  exact k

variable [MetricSpace X] {D : Divisor X}

theorem leastBounds :
  ∀ {Y : Type u} [MetricSpace Y], IsMetricGraph Y → ∀ (D : Divisor Y)
    (M : Submodule T (Y → T)), (↑M : Set (Y → T)) ⊆ H0 D → M ≠ ⊥ →
    (∃ q, IsCompact (normalized D M q)) →
    ∀ {I : Type v} [Fintype I] [Nonempty I] (p : I → Y) (a : I → ℝ),
      ∃ u : RationalFunction Y, tropicalize u.val ∈ M ∧
        (∀ i, a i ≤ u.val (p i)) ∧ (∃ i, a i = u.val (p i)) ∧
        ∀ f ∈ M, (∀ i, scalar (a i) ≤ f (p i)) → tropicalize u.val ≤ f := by
  intro Y _ g D M sub n cp I _ _ p a
  obtain ⟨s,_,m⟩ := subWitness sub n
  have l := sampleNonzero p a m
  obtain ⟨u,h,_⟩ := compactNormal g sub l cp
  obtain ⟨f,_,rfl⟩ := realSection g sub h.1
  exact ⟨f,h.1,normalBounds p a h⟩

theorem closedNorm (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (c : IsClosed {f : X →ᵤ ℝ | tropicalize (UniformFun.toFun f) ∈ M}) (q : X) :
    IsCompact (normalized D M q) := by
  have e : normalized D M q = normalized D (H0 D) q ∩
      {f : X →ᵤ ℝ | tropicalize (UniformFun.toFun f) ∈ M} := by
    ext f
    constructor
    · rintro ⟨v,h,m,z,rfl⟩
      exact ⟨⟨v,h,sub m,z,rfl⟩,m⟩
    rintro ⟨⟨v,h,_,z,rfl⟩,m⟩
    exact ⟨v,h,m,z,rfl⟩
  rw [e]
  exact ((compactness g D).2.1 q).inter_right c

end TropicalRR.After026
