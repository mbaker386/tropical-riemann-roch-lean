module
public import TropicalRR.Divisors
public import Mathlib.Analysis.Convex.Function

@[expose] public section
noncomputable section
namespace TropicalRR.Interval
open Set
universe u

def secant (L a b : ℝ) := (b - a) / L
def sharp (L a b x : ℝ) : ℝ :=
  min (a + (⌈secant L a b⌉ : ℤ) * x)
      (b + (⌈-secant L a b⌉ : ℤ) * (L - x))
def knot (L a b : ℝ) : ℝ :=
  L * (secant L a b - (⌊secant L a b⌋ : ℤ))

/-- Closed pieces meet at their specified function values. -/
def AffinePieces {L : ℝ} (p : Partition L) (m : Fin p.n → ℤ) (f : ℝ → ℝ) : Prop :=
  ∀ i, ∀ s ∈ Icc (p.lo i) (p.hi i), f s = f (p.lo i) + (m i : ℝ) * (s - p.lo i)
def IntegralPL (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ p : Partition L, ∃ m, AffinePieces p m f
def ConcaveExtension (L a b : ℝ) (f : ℝ → ℝ) : Prop :=
  f 0 = a ∧ f L = b ∧ IntegralPL L f ∧ ConcaveOn ℝ (Icc 0 L) f

/-- Slopes measured *towards* the right and *towards* the left, respectively. -/
def rightOut (L : ℝ) (f : ℝ → ℝ) (x : ℝ) (m : ℤ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ 0 ≤ x ∧ x + r ≤ L ∧
    ∀ t ∈ Icc 0 r, f (x + t) = f x + (m : ℝ) * t
def leftOut (L : ℝ) (f : ℝ → ℝ) (x : ℝ) (m : ℤ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ x ≤ L ∧ r ≤ x ∧
    ∀ t ∈ Icc 0 r, f (x - t) = f x + (m : ℝ) * t
def InteriorCoeff (L : ℝ) (f : ℝ → ℝ) (x : ℝ) (n : ℤ) : Prop :=
  ∃ l r : ℤ, leftOut L f x l ∧ rightOut L f x r ∧ n = -(l + r)

def pieceDivisor {X : Type u} (c : Chart X) (p : Partition c.len)
    (m : Fin p.n → ℤ) : Divisor X :=
  ∑ i, contribution (c.run (p.lo i)) (c.run (p.hi i)) (m i)

def HasPieceDivisor {X : Type u} (c : Chart X) (f : ℝ → ℝ) (D : Divisor X) : Prop :=
  ∃ p : Partition c.len, ∃ m, AffinePieces p m f ∧ pieceDivisor c p m = D
end TropicalRR.Interval
