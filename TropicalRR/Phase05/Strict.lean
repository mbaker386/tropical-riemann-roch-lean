module
public import TropicalRR.Phase05.Persistence
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable {k : ℕ}

def wins (f : Fin k → X → ℝ) (i : Fin k) : Set (Fin k → ℝ) :=
  {t | ∃ x, ∀ j, i ≠ j → f i x + t i < f j x + t j}

theorem winsOpen (f : Fin k → X → ℝ) (i : Fin k) : IsOpen (wins f i) := by
  let V := fun x => {t : Fin k → ℝ | ∀ j, i ≠ j → f i x + t i < f j x + t j}
  rw [show wins f i = ⋃ x, V x by ext; simp [wins,V]]
  apply isOpen_iUnion
  intro x
  apply finiteOpen
  intro j
  apply finiteOpen
  intro _
  exact isOpen_lt (continuous_const.add (continuous_apply i))
    (continuous_const.add (continuous_apply j))

theorem winsMono (f : Fin k → X → ℝ) (i : Fin k) (t u : Fin k → ℝ)
    (h : t ∈ wins f i) (a : t ≤ u) (b : t i = u i) : u ∈ wins f i := by
  obtain ⟨x,w⟩ := h
  refine ⟨x,fun j n => ?_⟩
  rw [← b]
  exact (w j n).trans_le (add_le_add le_rfl (a j))

theorem strictWitnesses :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
    ∀ {k : ℕ}, 0 < k → ∀ f : Fin k → X → ℝ, (∀ i, Continuous (f i)) →
    (independent f ↔ ∃ a : Fin k → ℝ, ∀ i, ∃ x, ∀ j, i ≠ j → f i x + a i < f j x + a j) := by
  intro X _ g k pos f c
  let _ : Nonempty (Fin k) := ⟨⟨0,pos⟩⟩
  constructor
  · intro z
    have cover (t) : ∃ i, t ∈ wins f i := by
      obtain ⟨x,i,w⟩ := z t
      exact ⟨i,x,w⟩
    obtain ⟨B,b,r⟩ := pairBound g f c
    obtain ⟨t,⟨_,m⟩,i,u⟩ := (monotoneCovers (wins f) (winsOpen f) cover (winsMono f)).2.2 B
    obtain ⟨x,w⟩ := m i (b.trans u)
    refine ⟨t,fun j => m j ?_⟩
    by_cases h : i = j
    · rw [← h]; exact b.trans u
    linarith [(abs_lt.mp (r j i x)).2,w j h]
  rintro ⟨t,h⟩ a
  have z : strictFamily (fun i x => f i x + t i) := h
  obtain ⟨x,i,w⟩ := strictIndependent z (fun j => a j - t j)
  exact ⟨x,i,fun j n => by linarith [w j n]⟩

end TropicalRR.After026
