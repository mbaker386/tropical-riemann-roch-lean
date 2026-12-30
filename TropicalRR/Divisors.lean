module
public import TropicalRR.Geometry.Comparison
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
open scoped Classical
universe u v
abbrev Divisor (X : Type u) := X →₀ ℤ
variable {X : Type u} {Y : Type v}

def point (x : X) : Divisor X := Finsupp.single x 1
def degree (D : Divisor X) : ℤ := Finsupp.degree D
def supp (D : Divisor X) : Set X := D.support
def Effective (D : Divisor X) : Prop := 0 ≤ D
def positivePart (D : Divisor X) : Divisor X := D ⊔ 0
def negativePart (D : Divisor X) : Divisor X := (-D) ⊔ 0

/-- Contribution of one oriented affine piece, with its *signed* slope. -/
def contribution (a b : X) (m : ℤ) : Divisor X :=
  Finsupp.single b m - Finsupp.single a m

variable [MetricSpace X] [MetricSpace Y]
def transportDivisor (φ : X ≃ᵢ Y) (D : Divisor X) : Divisor Y :=
  Finsupp.equivMapDomain φ.toEquiv D
def Supports (M : Model X) (D : Divisor X) : Prop := supp D ⊆ M.verts
def genusOn (M : Model X) : ℤ := (M.size : ℤ) - M.verts.card + 1
def canonicalOn (M : Model X) : Divisor X :=
  (∑ e : M.Edge, (point (M.edge e).src + point (M.edge e).dst)) -
    (2 : ℤ) • ∑ x ∈ M.verts, point x

/-- These choices agree with calculation on any model by Next.modelInvariants. -/
def genus (g : IsMetricGraph X) : ℤ := genusOn (Classical.choice g)
def canonical (g : IsMetricGraph X) : Divisor X := canonicalOn (Classical.choice g)

def AffineOnModel (M : Model X) (f : X → ℝ) (m : M.Edge → ℤ) : Prop :=
  ∀ e, ∀ s ∈ (M.edge e).dom,
    f ((M.edge e).run s) = f (M.edge e).src + (m e : ℝ) * s

def IsRational (f : X → ℝ) : Prop := ∃ M : Model X, ∃ m, AffineOnModel M f m
abbrev RationalFunction (X : Type u) [MetricSpace X] := {f : X → ℝ // IsRational f}

def divOn (M : Model X) (m : M.Edge → ℤ) : Divisor X :=
  ∑ e, contribution (M.edge e).src (M.edge e).dst (m e)

def HasDivisor (f : X → ℝ) (D : Divisor X) : Prop :=
  ∃ M : Model X, ∃ m, AffineOnModel M f m ∧ divOn M m = D

/-- Use an actual affine witness. No uniqueness premise. -/
def principal (f : RationalFunction X) : Divisor X :=
  divOn f.property.choose f.property.choose_spec.choose

/-- Outgoing integer slope on an initial segment, measured away from c.src. -/
def HasOutgoing (f : X → ℝ) (c : Chart X) (m : ℤ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ c.len ∧
    ∀ t ∈ Icc 0 r, f (c.run t) = f c.src + (m : ℝ) * t

def outOn (M : Model X) (m : M.Edge → ℤ) (x : X) (i : M.EndAt x) : ℤ :=
  if i.val.2 then -(m i.val.1) else m i.val.1

def LinearlyEquivalent (D D' : Divisor X) : Prop :=
  ∃ f : RationalFunction X, D' = D + principal f
def completeSystem (D : Divisor X) : Set (Divisor X) :=
  {D' | Effective D' ∧ LinearlyEquivalent D D'}
def RegularAt (D : Divisor X) (f : RationalFunction X) (x : X) : Prop :=
  0 ≤ (D + principal f) x
def PoleOrder (D : Divisor X) (f : RationalFunction X) (x : X) (m : ℕ) : Prop :=
  0 < m ∧ (D + principal f) x = -(m : ℤ)
def FiniteSection (D : Divisor X) (f : RationalFunction X) : Prop :=
  Effective (D + principal f)
def EmptySystem (D : Divisor X) : Prop := ¬ ∃ f : RationalFunction X, FiniteSection D f
def Test (D E : Divisor X) : Prop := Effective E ∧ EmptySystem (D - E)
def MinTest (D E : Divisor X) : Prop :=
  Test D E ∧ ∀ F, Test D F → degree E ≤ degree F

/-- The range is in ℕ because tests are effective. Attainment is proved in Next.testAttained. -/
def tau (D : Divisor X) : ℕ := sInf {k : ℕ | ∃ E, Test D E ∧ degree E = (k : ℤ)}
def rank (D : Divisor X) : ℤ := (tau D : ℤ) - 1
def RankDetermining (A : Set X) : Prop :=
  ∀ D : Divisor X, ∃ E, MinTest D E ∧ supp E ⊆ A
end TropicalRR
