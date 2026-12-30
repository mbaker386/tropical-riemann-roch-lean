module
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! Geometry of the charts. A chart is read only on its closed interval.
All chart comparisons below are over the named point space. -/
noncomputable section
namespace TropicalRR
open Set
open scoped Classical
universe u v

structure Chart (X : Type u) where
  len : ℝ
  pos : 0 < len
  run : ℝ → X

namespace Chart
variable {X : Type u} (c : Chart X)
abbrev dom := Icc 0 c.len
abbrev interior := Ioo 0 c.len
def param (s : c.dom) := c.run s.val
def src := c.run 0
def dst := c.run c.len
def closedArc := c.run '' c.dom
def openArc := c.run '' c.interior
def flip : Chart X := ⟨c.len, c.pos, fun s => c.run (c.len - s)⟩
def orient (rev : Bool) := if rev then c.flip else c
def part (a b : ℝ) (_ha : 0 ≤ a) (hab : a < b) (_hb : b ≤ c.len) : Chart X :=
  ⟨b - a, sub_pos.mpr hab, fun s => c.run (a + s)⟩
def before (s : c.interior) : Chart X :=
  ⟨s.val, s.property.1, c.run⟩
def after (s : c.interior) : Chart X :=
  ⟨c.len - s.val, sub_pos.mpr s.property.2, fun t => c.run (s.val + t)⟩
def Agrees (d : Chart X) : Prop :=
  c.len = d.len ∧ ∀ s ∈ c.dom, c.run s = d.run s
def push {Y : Type v} (φ : X → Y) : Chart Y :=
  ⟨c.len, c.pos, φ ∘ c.run⟩
end Chart

/-- Finite family with named endpoints. No metric or injectivity yet. -/
structure Atlas (X : Type u) where
  verts : Finset X
  size : ℕ
  nonempty : 0 < size
  edge : Fin size → Chart X
  left_mem : ∀ e, (edge e).src ∈ verts
  right_mem : ∀ e, (edge e).dst ∈ verts

namespace Atlas
variable {X : Type u} (A : Atlas X)
abbrev Edge := Fin A.size
def Adj (x y : X) : Prop :=
  ∃ e : A.Edge, ((A.edge e).src = x ∧ (A.edge e).dst = y) ∨
                ((A.edge e).dst = x ∧ (A.edge e).src = y)
def Connected : Prop := ∀ x ∈ A.verts, ∀ y ∈ A.verts, Relation.ReflTransGen A.Adj x y

/-- A move may run in either direction, starting or stopping inside an edge. -/
inductive Chain : X → X → ℝ → Prop where
  | nil (x : X) : Chain x x 0
  | step {x : X} {l : ℝ} (e : A.Edge) {s t : ℝ}
      (hs : s ∈ (A.edge e).dom) (ht : t ∈ (A.edge e).dom)
      (prev : Chain x ((A.edge e).run s) l) :
      Chain x ((A.edge e).run t) (l + |t - s|)

def costs (x y : X) : Set ℝ := {l | A.Chain x y l}
def chainDist (x y : X) : ℝ := sInf (A.costs x y)
def EdgeLip (h : X → ℝ) : Prop :=
  ∀ e, LipschitzOnWith 1 (h ∘ (A.edge e).run) (A.edge e).dom
def MetricByChains [MetricSpace X] : Prop :=
  ∀ x y, (A.costs x y).Nonempty ∧ IsGLB (A.costs x y) (dist x y)
def LipTest [MetricSpace X] : Prop :=
  ∀ h : X → ℝ, LipschitzWith 1 h ↔ A.EdgeLip h
end Atlas

/-- The purely combinatorial partition and incidence conditions. -/
structure Cells (X : Type u) extends Atlas X where
  inj : ∀ e, InjOn (edge e).run (edge e).dom
  off : ∀ e, Disjoint (edge e).openArc (↑verts : Set X)
  disjoint : ∀ e f, e ≠ f → Disjoint (edge e).openArc (edge f).openArc
  cover : ∀ x : X, x ∉ verts → ∃ e, x ∈ (edge e).openArc
  connected : toAtlas.Connected

/-- Loopless decomposition of the specified metric space. Distinct ends
follow from positive length and closed-interval injectivity. -/
structure Model (X : Type u) [MetricSpace X] extends Cells X where
  pathMetric : toAtlas.MetricByChains

def IsMetricGraph (X : Type u) [MetricSpace X] : Prop := Nonempty (Model X)

namespace Model
variable {X : Type u} [MetricSpace X] (M : Model X)
abbrev Vertex := ↥M.verts
abbrev Height := M.Vertex → ℝ
abbrev Edge := Fin M.size
def start (e : M.Edge) : M.Vertex := ⟨(M.edge e).src, M.left_mem e⟩
def finish (e : M.Edge) : M.Vertex := ⟨(M.edge e).dst, M.right_mem e⟩
def Simple : Prop :=
  Function.Injective (fun e : M.Edge => ({(M.edge e).src, (M.edge e).dst} : Set X))
/-- False denotes the start, true the finish, for each separately indexed edge. -/
abbrev EndAt (x : X) :=
  {i : M.Edge × Bool // ((M.edge i.1).orient i.2).src = x}
def valence (x : X) : ℕ := if x ∈ M.verts then Nat.card (M.EndAt x) else 2
end Model
end TropicalRR
