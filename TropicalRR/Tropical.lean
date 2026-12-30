module
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Congruence.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.ENat.Lattice

@[expose] public section
noncomputable section
namespace TropicalRR
open scoped Classical
universe u v w
abbrev T := MinTropical (WithTop ℝ)
def scalar (a : ℝ) : T := MinTropical.trop (a : WithTop ℝ)
abbrev Dual (M : Type v) [AddCommMonoid M] [Module T M] := Module.Dual T M
abbrev Free (X : Type u) := X →₀ T
variable {X : Type u} {M : Type v} [AddCommMonoid M] [Module T M]
    {N : Type w} [AddCommMonoid N] [Module T N]

def tropLE (m n : M) : Prop := m + n = m
def generator (x : X) : Free X := Finsupp.single x 1
def extend (v : X → M) : Free X →ₗ[T] M := Finsupp.linearCombination T v

/-- Literal intersection of the congruences imposing the given pairs. -/
def generated (R : M → M → Prop) : ModuleCon T M where
  r a b := ∀ c : ModuleCon T M, (∀ x y, R x y → c.r x y) → c.r a b
  iseqv := {
    refl := fun a c _ => c.iseqv.refl a
    symm := fun h c hc => c.iseqv.symm (h c hc)
    trans := fun h k c hc => c.iseqv.trans (h c hc) (k c hc) }
  add' := fun h k c hc => c.add' (h c hc) (k c hc)
  smul := fun s _ _ h c hc => c.smul s (h c hc)

def projection (c : ModuleCon T M) : M →ₗ[T] c.Quotient where
  toFun a := Quotient.mk c.toSetoid a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def IsSeparated (M : Type v) [AddCommMonoid M] [Module T M] : Prop :=
  Function.Injective (Module.Dual.eval T M)
def separation (M : Type v) [AddCommMonoid M] [Module T M] : ModuleCon T M :=
  ModuleCon.ker (Module.Dual.eval T M).toDistribMulActionHom

def IsEvaluation (ι : M →ₗ[T] (X → T)) : Prop :=
  Function.Injective ι ∧ ∀ m, m ≠ 0 → ∀ x, ι m x ≠ 0
def PreservesEvaluations (ι : M →ₗ[T] (X → T)) (κ : N →ₗ[T] (X → T))
    (φ : M ≃ₗ[T] N) : Prop :=
  ∃ c : X → ℝ, ∀ m x, κ (φ m) x = scalar (c x) * ι m x

def SampleWorks (S : Set (X → T)) (u : X → T) (k : ℕ) (A : Finset X) : Prop :=
  ∃ p : Fin k ↪ X, (∀ i, p i ∉ A) ∧
    ∀ f ∈ S, (∀ i, u (p i) ≤ f (p i)) → ∀ x, u x ≤ f x

def SampleSize (S : Set (X → T)) (k : ℕ) : Prop :=
  0 < k ∧ ∃ u ∈ S, u ≠ 0 ∧ (∀ x, u x ≠ 0) ∧ ∀ A, SampleWorks S u k A

/-- Evaluations are indexed by X, even if two coordinates agree on all sections. -/
def evaluationDimension (S : Set (X → T)) : ℕ∞ :=
  if ∀ f ∈ S, f = 0 then 0
  else sInf {d : ℕ∞ | ∃ k : ℕ, SampleSize S k ∧ d = k}

end TropicalRR
