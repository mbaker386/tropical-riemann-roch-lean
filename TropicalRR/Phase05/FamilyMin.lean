module
public import TropicalRR.Phase05.Contact
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable {I : Type v} [Fintype I] [Nonempty I] {M : Submodule T (X → T)}

def minValue (f : I → ℝ) : ℝ := f (Classical.choose (finiteMinimum f))

theorem minAttained (f : I → ℝ) : ∃ i, minValue f = f i :=
  ⟨Classical.choose (finiteMinimum f),rfl⟩

theorem minBelow (f : I → ℝ) (i : I) : minValue f ≤ f i :=
  Classical.choose_spec (finiteMinimum f) i

theorem minLower {f : I → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ minValue f :=
  h _

def envelope (f : I → X → ℝ) (x : X) := minValue (fun i => f i x)

theorem envelopeAt {f : I → X → ℝ} {i : I} {x : X}
    (w : ∀ j, i ≠ j → f i x < f j x) : envelope f x = f i x := by
  apply le_antisymm (minBelow _ i)
  apply minLower
  intro j
  by_cases a : i = j
  · rw [a]
  exact (w j a).le

theorem envelopeSum (f : I → X → ℝ) :
    tropicalize (envelope f) = ∑ i, tropicalize (f i) := by
  funext x
  apply le_antisymm
  · exact sumAbove _ x _ (fun i => scalarLe.mpr (minBelow (fun j => f j x) i))
  obtain ⟨i,h⟩ := minAttained (fun j => f j x)
  change _ ≤ scalar (minValue (fun j => f j x))
  rw [h]
  exact leastSum (fun j => tropicalize (f j)) i x

theorem envelopeMem {f : I → X → ℝ} (m : ∀ i, tropicalize (f i) ∈ M) :
    tropicalize (envelope f) ∈ M := by
  rw [envelopeSum]
  exact sumSections _ m

theorem finiteOpen {Y : Type u} [TopologicalSpace Y] {J : Sort v} [Finite J]
    {P : Y → J → Prop} (h : ∀ j, IsOpen {y | P y j}) : IsOpen {y | ∀ j, P y j} := by
  rw [show {y | ∀ j, P y j} = ⋂ j, {y | P y j} by ext; simp]
  exact isOpen_iInter_of_finite h

variable {k : ℕ}

def strictFamily (f : Fin k → X → ℝ) := ∀ i, ∃ x, ∀ j, i ≠ j → f i x < f j x

theorem strictIndependent [Nonempty (Fin k)] {f : Fin k → X → ℝ}
    (h : strictFamily f) : independent f := by
  intro a
  obtain ⟨i,b⟩ := finiteMinimum a
  obtain ⟨x,t⟩ := h i
  exact ⟨x,i,fun j n => add_lt_add_of_lt_of_le (t j n) (b j)⟩

theorem strictPoints [MetricSpace X] {D : Divisor X} (g : IsMetricGraph X)
    (sub : (M : Set (X → T)) ⊆ H0 D) {f : Fin k → X → ℝ}
    (m : ∀ i, tropicalize (f i) ∈ M) (w : strictFamily f) (A : Finset X) :
    ∃ p : Fin k ↪ X, (∀ i, ∀ j, i ≠ j → f i (p i) < f j (p i)) ∧ ∀ i, p i ∉ A := by
  let V := {p : Fin k → X | ∀ i j, i ≠ j → f i (p i) < f j (p i)}
  have h : IsOpen V := by
    apply finiteOpen
    intro i
    apply finiteOpen
    intro j
    apply finiteOpen
    intro _
    exact isOpen_lt ((sectionCont g sub (m i)).comp (continuous_apply i))
      ((sectionCont g sub (m j)).comp (continuous_apply i))
  choose p hp using w
  exact freshTuple g A h ⟨p,hp⟩

end TropicalRR.After026
