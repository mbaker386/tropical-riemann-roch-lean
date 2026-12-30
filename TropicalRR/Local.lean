module
public import TropicalRR.Stars
public import TropicalRR.Interval

/-! Closed stars and pairs of local functions and principal parts in Appendix A. -/
@[expose] public section
noncomputable section
namespace TropicalRR.Star
open Set
universe u
variable {X : Type u} [MetricSpace X] {D : Divisor X} (S : Star D)

def region : Set X := {x | ∃ i, x ∈ (S.arm i).closedArc}

def tip (i : Fin S.n) : S.region :=
  ⟨(S.arm i).dst, i, (S.arm i).len, ⟨(S.arm i).pos.le, le_rfl⟩, rfl⟩

/-- Only restrictions to S are read. A real-valued extension outside S is arbitrary. -/
def localData (f : X → ℝ) (m : Fin S.n → ℤ) : Prop :=
  ∀ i, let c := S.arm i
    HasOutgoing f c (m i) ∧ Interval.IntegralPL c.len (f ∘ c.run) ∧
    ConcaveOn ℝ c.dom (f ∘ c.run)

def restrict (f : X → T) : S.region → T := fun x => f x.val

def regular : Set (S.region → T) :=
  {h | h = 0 ∨ ∃ f m, S.localData f m ∧ (∑ i, m i) ≤ D S.center ∧
    h = S.restrict (tropicalize f)}

def pairs : Set ((S.region → T) × T) :=
  {p | ∃ f m, S.localData f m ∧ (∑ i, m i) ≤ D S.center + 1 ∧
    p.1 = S.restrict (tropicalize f) ∧
    p.2 = if (∑ i, m i) = D S.center + 1 then scalar (f S.center) else 0}

def pairModule := Submodule.span T S.pairs
def rho : S.pairModule →ₗ[T] T where
  toFun p := p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def tipValue (i : Fin S.n) : S.pairModule →ₗ[T] T where
  toFun p := p.val.1 (S.tip i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def delete : S.pairModule →ₗ[T] Free X :=
  ∑ i, (S.tipValue i).smulRight (generator (S.arm i).dst)
def keep : S.pairModule →ₗ[T] Free X :=
  S.delete + S.rho.smulRight (generator S.center)
end TropicalRR.Star
