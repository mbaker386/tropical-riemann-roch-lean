module
public import TropicalRR.Phase05.SeriesUpper
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo

theorem pairBound [MetricSpace X] (g : IsMetricGraph X) {k : ℕ} [Nonempty (Fin k)]
    (f : Fin k → X → ℝ) (c : ∀ i, Continuous (f i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ i j x, |f i x - f j x| < B := by
  let _ := compactModel (Classical.choice g)
  let _ := graphPoint g
  let d := fun p : Fin k × Fin k => fun x => |f p.1 x - f p.2 x|
  have b (p) : ∃ t, ∀ x, d p x ≤ t := by
    obtain ⟨y,_,w⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (((c p.1).sub (c p.2)).abs.continuousOn)
    exact ⟨d p y,fun x => w (mem_univ x)⟩
  choose t h using b
  obtain ⟨p,_,r⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  refine ⟨|t p|+1,by linarith [abs_nonneg (t p)],fun i j x => ?_⟩
  exact ((h (i,j) x).trans (r _ (Finset.mem_univ _))).trans_lt (by linarith [le_abs_self (t p)])

theorem persistence :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
    ∀ {k n : ℕ} (e : Fin k ↪ Fin n) (f : Fin n → X → ℝ),
      0 < k → (∀ i, Continuous (f i)) → ¬ independent (f ∘ e) → ¬ independent f := by
  intro X _ g k n e f pos c z
  let u : Fin k := ⟨0,pos⟩
  let _ : Nonempty (Fin n) := ⟨e u⟩
  obtain ⟨B,_,b⟩ := pairBound g f c
  obtain ⟨a,w⟩ := not_forall.mp z
  let t := Function.extend e a (fun _ => B + a u)
  have ext (i) : t (e i) = a i := e.injective.extend_apply _ _ i
  intro h
  obtain ⟨x,i,r⟩ := h t
  by_cases y : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := y
    refine w ⟨x,j,fun l ne => ?_⟩
    simpa only [Function.comp_apply,ext] using r (e l) (e.injective.ne ne)
  have l := r (e u) (fun q => y ⟨u,q.symm⟩)
  have m : t i = B + a u := Function.extend_apply' _ _ _ y
  rw [ext,m] at l
  linarith [(abs_lt.mp (b (e u) i x)).2]

end TropicalRR.After026
