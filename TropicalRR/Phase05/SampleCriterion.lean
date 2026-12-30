module
public import TropicalRR.Phase05.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

theorem emptySampleObstruction :
  ∀ {X : Type u} (S : Set (X → T)) (u : X → ℝ), tropicalize u ∈ S →
    ¬ (((∅ : Finset X).Nonempty →
      ∀ f ∈ S, (∀ x ∈ (∅ : Finset X), scalar (u x) ≤ f x) → tropicalize u ≤ f) ↔
      (∀ f : X → ℝ, tropicalize f ∈ S →
        ∃ x ∈ (∅ : Finset X), ∀ y, f x - u x ≤ f y - u y)) := by
  intro X S u m h
  obtain ⟨x,hx,_⟩ := h.mp (fun n => (Finset.not_nonempty_empty n).elim) u m
  exact Finset.notMem_empty x hx

variable {M : Submodule T (X → T)} {I : Type v} [Fintype I] [Nonempty I]
variable [MetricSpace X] {D : Divisor X}

theorem nonemptyMinimum :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ (D : Divisor X)
    (M : Submodule T (X → T)), (M : Set (X → T)) ⊆ H0 D →
    ∀ (u : X → ℝ), tropicalize u ∈ M → ∀ (S : Finset X) (_hS : S.Nonempty),
      (∀ f ∈ M, (∀ x ∈ S, scalar (u x) ≤ f x) → tropicalize u ≤ f) ↔
      (∀ f : X → ℝ, tropicalize f ∈ M →
        ∃ x ∈ S, ∀ y, f x - u x ≤ f y - u y) := by
  intro X _ _ D M sub u _ S ne
  constructor
  · intro h f m
    obtain ⟨x,hx,w⟩ := Finset.exists_min_image S (fun x => f x - u x) ne
    let a := f x - u x
    have bound (y) (hy : y ∈ S) : u y ≤ f y - a := by
      have e : a ≤ f y - u y := w y hy
      linarith
    have r := tropLe.mp (h _ (minusMem m a) (fun y hy => scalarLe.mpr (bound y hy)))
    refine ⟨x,hx,fun y => ?_⟩
    change a ≤ _
    have r' : u y ≤ f y - a := r y
    linarith
  intro h s hs b
  rcases sub hs with rfl|⟨f,_,rfl⟩
  · exact fun _ => MinTropical.le_zero _
  obtain ⟨x,hx,w⟩ := h f.val hs
  apply tropLe.mpr
  intro y
  have l : u x ≤ f.val x := scalarLe.mp (b _ hx)
  linarith [w y]

theorem tupleMinimum (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    {u : X → ℝ} (m : tropicalize u ∈ M) (p : I → X) :
    (∀ f ∈ M, (∀ i, scalar (u (p i)) ≤ f (p i)) → tropicalize u ≤ f) ↔
    (∀ f : X → ℝ, tropicalize f ∈ M →
      ∃ i, ∀ y, f (p i) - u (p i) ≤ f y - u y) := by
  have id := nonemptyMinimum g D M sub u m (Finset.univ.image p)
    (Finset.univ_nonempty.image p)
  simpa only [Finset.forall_mem_image,Finset.exists_mem_image,Finset.mem_univ,forall_const,
    true_and] using id

end TropicalRR.After026
