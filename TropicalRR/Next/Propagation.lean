module
public import TropicalRR.Next.HeightOrder
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {M : Model X} {D : Divisor X}

def admissible (M : Model X) (D : Divisor X) : Set M.Height :=
  {x | 0 ≤ x ∧ ∀ v, 0 < x v → x ∈ failsAt M D v}

def unboundedAt (M : Model X) (D : Divisor X) (v : M.Vertex) : Prop :=
  ∀ R : ℝ, ∃ x ∈ admissible M D, R < x v

def joins (M : Model X) (e : M.Edge) (v w : M.Vertex) : Prop :=
  (M.start e = v ∧ M.finish e = w) ∨ (M.start e = w ∧ M.finish e = v)

theorem joinedTerm (e : M.Edge) {v w : M.Vertex} (h : joins M e v w) (x : M.Height) :
    endTerm M x v e = ⌈(x w - x v) / (M.edge e).len⌉ := by
  have n : M.start e ≠ M.finish e := fun a => endsNe M.toCells e (congrArg Subtype.val a)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [endTerm,n.symm,slope]
  simp [endTerm,n,slope,← neg_div,neg_sub]

theorem oneLarge {e : M.Edge} {z y : M.Height} {v : M.Vertex}
    (a : z ≤ y) (b : z v = y v)
    (w : endTerm M z v e + (D v.val - ceilingSum M z v + 1) ≤ endTerm M y v e) :
    y ∈ failsAt M D v := by
  let k := D v.val - ceilingSum M z v + 1
  have le (j : M.Edge) : endTerm M z v j + (if e = j then k else 0) ≤ endTerm M y v j := by
    split
    · subst j; exact w
    rw [add_zero]
    exact fixedTerm a b j
  have i := Finset.sum_le_sum (s := Finset.univ) (fun j _ => le j)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ e)] at i
  change ceilingSum M z v + k ≤ ceilingSum M y v at i
  change D v.val < ceilingSum M y v
  unfold k at i
  omega

theorem acrossEdge {v w : M.Vertex} (e : M.Edge) (a : joins M e v w)
    (u : unboundedAt M D w) : unboundedAt M D v := by
  intro R
  let r := R+1
  have gt : R < r := lt_add_one _
  let z : M.Height := fun i => if i = v then r else 0
  have zv : z v = r := ite_eq_left rfl
  let k := endTerm M z v e + (D v.val - ceilingSum M z v + 1)
  obtain ⟨x,h,b⟩ := u ((k : ℝ) * (M.edge e).len + r)
  by_cases l : R < x v
  · exact ⟨x,h,l⟩
  let y : M.Height := fun i => if i = v then r else x i
  have yv : y v = r := ite_eq_left rfl
  have xy : x ≤ y := by
    intro i
    unfold y
    split
    · subst i; exact (le_of_not_gt l).trans gt.le
    exact le_rfl
  have zy : z ≤ y := by
    intro i
    unfold z y
    split
    · exact le_rfl
    exact h.1 i
  have key : y ∈ failsAt M D v := by
    apply oneLarge (e := e) zy (zv.trans yv.symm)
    rw [joinedTerm e a y,yv]
    have p : (k:ℝ) < (y w - r) / (M.edge e).len :=
      (lt_div_iff₀ (M.edge e).pos).mpr (lt_sub_iff_add_lt.mpr (b.trans_le (xy w)))
    exact (Int.lt_ceil.mpr p).le
  refine ⟨y,⟨le_trans h.1 xy,fun i p => ?_⟩,gt.trans_eq yv.symm⟩
  by_cases q : i = v
  · subst i; exact key
  have eq : x i = y i := (ite_eq_right q).symm
  exact failsUp M D i x y (h.2 i (eq.symm ▸ p)) xy eq

theorem acrossPath {x y : X} (p : Relation.ReflTransGen M.Adj x y)
    (h : ∀ i : x ∈ M.verts, unboundedAt M D ⟨x,i⟩) :
    ∀ i : y ∈ M.verts, unboundedAt M D ⟨y,i⟩ := by
  induction p with
  | refl => exact h
  | tail _ step ih =>
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step
    · exact fun _ => acrossEdge e (.inr ⟨rfl,rfl⟩) (ih (M.left_mem e))
    exact fun _ => acrossEdge e (.inl ⟨rfl,rfl⟩) (ih (M.right_mem e))

end TropicalRR.Next
