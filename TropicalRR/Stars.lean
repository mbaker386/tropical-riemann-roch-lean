module
public import TropicalRR.Sections

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u
variable {X : Type u} [MetricSpace X]

/-- All geometric arms, including ones crossing a bivalent auxiliary vertex. -/
structure Star (D : Divisor X) where
  center : X
  n : ℕ
  pos : 0 < n
  arm : Fin n → Chart X
  directions : Directions center arm
  meet : ∀ i j, i ≠ j → (arm i).closedArc ∩ (arm j).closedArc ⊆ {center}
  clear : ∀ i, ∀ x ∈ (arm i).openArc, ¬Branch x ∧ D x = 0

variable {D : Divisor X}

def Star.Realized (S : Star D) (M : Model X) : Prop :=
  M.Simple ∧ Supports M D ∧ S.center ∈ M.verts ∧
  ∃ σ : Fin S.n ≃ M.EndAt S.center, ∀ i,
    (S.arm i).Agrees ((M.edge (σ i).val.1).orient (σ i).val.2)

def endpointTerm (S : Star D) (n : Fin S.n → ℤ) : Free X :=
  ∑ i, scalar ((S.arm i).len * (n i : ℝ)) • generator (S.arm i).dst

def starPair (D : Divisor X) (a b : Free X) : Prop :=
  ∃ (S : Star D) (n : Fin S.n → ℤ), (∑ i, n i) = D S.center + 1 ∧
    a = generator S.center + endpointTerm S n ∧ b = endpointTerm S n

def starCon (D : Divisor X) := generated (starPair D)
abbrev Q (D : Divisor X) := (starCon D).Quotient
def rawPoint (D : Divisor X) (x : X) : Q D := projection (starCon D) (generator x)
abbrev H1 (D : Divisor X) := (separation (Q D)).Quotient
def pointClass (D : Divisor X) (x : X) : H1 D :=
  projection (separation (Q D)) (rawPoint D x)
def pointEvaluation (D : Divisor X) : Dual (H1 D) →ₗ[T] (X → T) :=
  LinearMap.pi (fun x => Module.Dual.eval T (H1 D) (pointClass D x))
def h1 (D : Divisor X) : ℕ∞ := evaluationDimension (Set.range (pointEvaluation D))

/-- The independent scalar constraint from §4.4, with all smaller sums. -/
def ScalarSolution (D : Divisor X) (u : X → T) : Prop :=
  ∀ (S : Star D) (n : Fin S.n → ℤ), (∑ i, n i) ≤ D S.center + 1 →
    extend u (endpointTerm S n) ≤ u S.center

end TropicalRR
