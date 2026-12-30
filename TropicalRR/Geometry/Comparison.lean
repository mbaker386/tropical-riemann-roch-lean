module
public import TropicalRR.Geometry.Charts

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
open scoped Classical
universe u v

/-- Abstract input graph. Here loops are allowed. Edge labels retain multiplicities. -/
structure Presentation where
  nv : ℕ
  ne : ℕ
  nonempty : 0 < ne
  tail : Fin ne → Fin nv
  head : Fin ne → Fin nv
  len : Fin ne → ℝ
  pos : ∀ e, 0 < len e
  connected : ∀ x y, Relation.ReflTransGen
    (fun a b => ∃ e, (tail e = a ∧ head e = b) ∨ (head e = a ∧ tail e = b)) x y

namespace Presentation
variable (P : Presentation)

/-- No inherited sum topology, and no metric instance installed here. -/
inductive Point where
  | vertex : Fin P.nv → Point
  | inside (e : Fin P.ne) : Ioo 0 (P.len e) → Point

def chart (e : Fin P.ne) : Chart P.Point where
  len := P.len e
  pos := P.pos e
  run s := if h : 0 < s then
             if h' : s < P.len e then .inside e ⟨s, h, h'⟩ else .vertex (P.head e)
           else .vertex (P.tail e)

def atlas : Atlas P.Point where
  verts := Finset.univ.image (Point.vertex (P := P))
  size := P.ne
  nonempty := P.nonempty
  edge := P.chart
  left_mem e := by
    apply Finset.mem_image.mpr
    exact ⟨P.tail e, Finset.mem_univ _, by simp [Chart.src, chart]⟩
  right_mem e := by
    apply Finset.mem_image.mpr
    exact ⟨P.head e, Finset.mem_univ _, by simp [Chart.dst, chart, P.pos e]⟩

def splitVertices : Finset P.Point :=
  P.atlas.verts ∪ ((Finset.univ.filter (fun e => P.tail e = P.head e)).image
    (fun e => (P.chart e).run (P.len e / 2)))
end Presentation

/-- A list of n positive pieces, represented by n+1 ordered cut coordinates. -/
structure Partition (L : ℝ) where
  n : ℕ
  pos : 0 < n
  x : Fin (n+1) → ℝ
  first : x 0 = 0
  last : x (Fin.last n) = L
  strict : StrictMono x

namespace Partition
variable {L : ℝ} (p : Partition L)
def lo (j : Fin p.n) := p.x j.castSucc
def hi (j : Fin p.n) := p.x j.succ
def width (j : Fin p.n) := p.hi j - p.lo j
end Partition

/-- Signed exhaustive list of fine edges, including actual chart equations.
The raw atlas argument also allows a presentation edge that is a loop. -/
structure Pieces {X : Type u} (A B : Atlas X) where
  keeps : A.verts ⊆ B.verts
  cuts : ∀ e : A.Edge, Partition (A.edge e).len
  index : (Σ e : A.Edge, Fin (cuts e).n) ≃ B.Edge
  rev : ∀ e, Fin (cuts e).n → Bool
  length_eq : ∀ e j, (B.edge (index ⟨e,j⟩)).len = (cuts e).width j
  eq_on : ∀ e j, ∀ t ∈ Icc 0 ((cuts e).width j),
    ((B.edge (index ⟨e,j⟩)).orient (rev e j)).run t =
      (A.edge e).run ((cuts e).lo j + t)

variable {X : Type u} [MetricSpace X] {Y : Type v} [MetricSpace Y]

abbrev CutData (M N : Model X) := Pieces M.toAtlas N.toAtlas

/-- Inclusion alone. The comparison with CutData is a separate obligation. -/
def Refines (N M : Model X) : Prop := M.verts ⊆ N.verts

structure SameCells (M N : Model X) where
  vertices : M.verts = N.verts
  index : M.Edge ≃ N.Edge
  rev : M.Edge → Bool
  eq_on : ∀ e, (M.edge e).Agrees ((N.edge (index e)).orient (rev e))

/-- Identification by the given map. Applications use a specified isometry. -/
def CarriesCells (φ : X ≃ᵢ Y) (M : Model X) (N : Model Y) : Prop :=
  φ '' (M.verts : Set X) = (N.verts : Set Y) ∧
  ∃ (σ : M.Edge ≃ N.Edge) (rev : M.Edge → Bool),
    ∀ e, ((M.edge e).push φ).Agrees ((N.edge (σ e)).orient (rev e))

/-- Intrinsic length and injectivity on the whole closed arm, allowing shortcuts. -/
def Segment (c : Chart X) : Prop :=
  InjOn c.run c.dom ∧ ContinuousOn c.run c.dom ∧
  ∀ a ∈ c.dom, ∀ b ∈ c.dom, a ≤ b →
    eVariationOn c.run (Icc a b) = ENNReal.ofReal (b - a)

/-- Both charts are read outwards. Compare actual points for a positive length. -/
def SameGerm (c d : Chart X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ c.len ∧ r ≤ d.len ∧ ∀ s ∈ Icc 0 r, c.run s = d.run s

def Directions (x : X) {n : ℕ} (cs : Fin n → Chart X) : Prop :=
  (∀ i, Segment (cs i) ∧ (cs i).src = x) ∧
  (∀ i j, SameGerm (cs i) (cs j) → i = j) ∧
  (∀ d : Chart X, Segment d → d.src = x → ∃ i, SameGerm d (cs i))

def Branch (x : X) : Prop :=
  ∃ c : Fin 3 → Chart X, (∀ i, Segment (c i) ∧ (c i).src = x) ∧
    ∀ i j, SameGerm (c i) (c j) → i = j

def restrictHeight {M N : Model X} (h : Refines N M) (t : N.Height) : M.Height :=
  fun x => t ⟨x.val, h x.property⟩

end TropicalRR
