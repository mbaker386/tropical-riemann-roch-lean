module
public import TropicalRR.Local

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set
universe u

abbrev Domain (X : Type u) [MetricSpace X] := {s : Set X // IsOpen s}

variable {X : Type u} [MetricSpace X]

def openPair (D : Divisor X) (U : Domain X) (p q : Free U.val) : Prop :=
  let push := extend (fun y : U.val => generator y.val)
  ∃ (S : Star D) (m : Fin S.n → ℤ), S.region ⊆ U.val ∧ (∑ i, m i) = D S.center + 1 ∧
    push p = generator S.center + endpointTerm S m ∧ push q = endpointTerm S m

abbrev OpenQ (D : Divisor X) (U : Domain X) := (generated (openPair D U)).Quotient
abbrev OpenH1 (D : Divisor X) (U : Domain X) := (separation (OpenQ D U)).Quotient

def openPoint (D : Divisor X) (U : Domain X) (y : U.val) : OpenQ D U :=
  projection (generated (openPair D U)) (generator y)

end TropicalRR.After044
