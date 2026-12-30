module
public import TropicalRR.Interval

@[expose] public section
noncomputable section
namespace TropicalRR
open scoped Classical
universe u v
variable {X : Type u} [MetricSpace X]

def slope (M : Model X) (t : M.Height) (e : M.Edge) : ℝ :=
  (t (M.finish e) - t (M.start e)) / (M.edge e).len
def Generic (M : Model X) (t : M.Height) : Prop :=
  ∀ e, ∀ m : ℤ, slope M t e ≠ (m : ℝ)

def ceilingSum (M : Model X) (t : M.Height) (x : M.Vertex) : ℤ :=
  ∑ e : M.Edge, ((if M.start e = x then ⌈slope M t e⌉ else 0) +
                  (if M.finish e = x then ⌈-slope M t e⌉ else 0))

def liftVertices (M : Model X) (a : M.Vertex → ℤ) : Divisor X :=
  ∑ x : M.Vertex, Finsupp.single x.val (a x)

/-- Intended for supporting models. Off-vertex coefficients are omitted. -/
def b (M : Model X) (D : Divisor X) (t : M.Height) : Divisor X :=
  liftVertices M (fun x => D x.val + 1 - ceilingSum M t x)

def ExtendsHeight (M : Model X) (t : M.Height) (f : X → ℝ) : Prop :=
  ∀ x : M.Vertex, f x.val = t x
def Interpolates (M : Model X) (t : M.Height) (f : X → ℝ) : Prop :=
  ∀ e, ∀ s ∈ (M.edge e).dom, f ((M.edge e).run s) =
    Interval.sharp (M.edge e).len (t (M.start e)) (t (M.finish e)) s

def IsMinimum (M : Model X) (d : M.Height → ℤ) (t : M.Height) : Prop :=
  Generic M t ∧ ∀ u, Generic M u → d t ≤ d u

def UnitLength (M : Model X) : Prop := ∀ e, (M.edge e).len = 1
def nu (M : Model X) (t : M.Height) : M.Vertex → ℤ :=
  fun x => ceilingSum M t x - 1

/-- The discrete side uses only endpoints. No metric rank or sections occur. -/
structure Incidence (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V

def incidence (M : Model X) : Incidence M.Vertex M.Edge := ⟨M.start, M.finish⟩

namespace Incidence
variable {V : Type u} {E : Type v} (G : Incidence V E) [Fintype E]

def laplacian (a : V → ℤ) (x : V) : ℤ :=
  ∑ e, ((if G.src e = x then a x - a (G.dst e) else 0) +
        (if G.dst e = x then a x - a (G.src e) else 0))

def discreteEmpty (D : V → ℤ) : Prop :=
  ¬ ∃ a : V → ℤ, ∀ x, 0 ≤ D x + G.laplacian a x

def discreteTest (D A : V → ℤ) : Prop := 0 ≤ A ∧ G.discreteEmpty (D - A)

def discreteRank [Fintype V] (D : V → ℤ) : ℤ :=
  (↑(sInf {k : ℕ | ∃ A, G.discreteTest D A ∧ (∑ x, A x) = (k : ℤ)}) : ℤ) - 1

def arrow (rev : E → Bool) (v w : V) : Prop :=
  ∃ e, (if rev e then (G.dst e, G.src e) else (G.src e, G.dst e)) = (v,w)
def Acyclic (rev : E → Bool) : Prop := ∀ v, ¬Relation.TransGen (G.arrow rev) v v

def indegree (rev : E → Bool) (v : V) : ℤ :=
  ∑ e, if (if rev e then G.src e else G.dst e) = v then 1 else 0

end Incidence
end TropicalRR
