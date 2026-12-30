module
public import TropicalRR.Phase05.CoverSelection
public import TropicalRR.Proofs.Covers
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo

theorem uniformOscillation [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : RationalFunction X, FiniteSection D f →
      ∀ x y, |f.val x - f.val y| < B := by
  let _ := compactModel (Classical.choice g)
  let _ := graphPoint g
  let F : X × X → ℝ := fun z => degree (positivePart D) * dist z.1 z.2
  have c : Continuous F := by unfold F; fun_prop
  obtain ⟨p,_,a⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.continuousOn
  refine ⟨|F p|+1,by linarith [abs_nonneg (F p)],fun f h x y => ?_⟩
  refine (slopeLipschitz g D f h x y).trans_lt ?_
  exact (show F (x,y) ≤ F p from a (mem_univ _)).trans_lt (by linarith [le_abs_self (F p)])

theorem selectionForSubmodule :
  ∀ {Y : Type u} [MetricSpace Y], IsMetricGraph Y → ∀ D : Divisor Y,
    ∀ M : Submodule T (Y → T), (↑M : Set (Y → T)) ⊆ H0 D →
    (∃ q, IsCompact (normalized D M q)) →
    ∀ {I : Type v} [Fintype I] [Nonempty I] (p : I ↪ Y) (m : I → ℕ),
    (∀ i, 0 < m i) → subTest D (requests p m) M →
    ∃ a : I → ℝ, ∀ f : RationalFunction Y, FiniteSection D f → tropicalize f.val ∈ M →
      ∀ i, (∀ j, f.val (p i) - a i ≤ f.val (p j) - a j) →
        (D + principal f) (p i) < (m i : ℤ) := by
  intro Y _ g D M sub cp I _ _ p m _ test
  obtain ⟨B,_,bound⟩ := uniformOscillation g D
  obtain ⟨t,⟨pos,good⟩,j,b⟩ := (monotoneCovers (deficient D M p m)
    (deficitOpen g sub cp p m) (deficitCover g sub p m test) (deficitMono p m)).2.2 B
  refine ⟨t,fun f h k i w => ?_⟩
  rcases (show 0 ≤ t i from pos i).eq_or_lt with z|a
  · have r := (abs_lt.mp (bound f h (p j) (p i))).2
    exfalso
    linarith [w j]
  exact good i a f h k w

theorem selectionDirect :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
  ∀ (D : Divisor X) {I : Type v} [Fintype I] [Nonempty I] (p : I ↪ X) (m : I → ℕ),
    (∀ i, 0 < m i) → Test D (requests p m) →
    ∃ t : I → ℝ, ∀ f : RationalFunction X, FiniteSection D f →
      ∀ i, (∀ j, f.val (p i) - t i ≤ f.val (p j) - t j) →
        (D + principal f) (p i) < (m i : ℤ) := by
  intro X _ g D I _ _ p m pos test
  obtain ⟨M,car,_⟩ := sectionModule g D
  have cp : ∃ q, IsCompact (normalized D M q) := by rw [car]; exact fullCompact g D
  obtain ⟨a,w⟩ := selectionForSubmodule g D M car.subset cp p m pos ((fullTest car).mpr test)
  exact ⟨a,fun f h => w f h (car.symm.subset (.inr ⟨f,h,rfl⟩))⟩

end TropicalRR.After026
