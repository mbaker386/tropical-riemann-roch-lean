module
public import TropicalRR.Next.NodeSum
public import TropicalRR.Next.Complement
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {M N : Model X} (C : CutData M N)

def spanLen (e : M.Edge) (j : Fin (innerCount C e+1)) := (N.edge (indexOf C e j)).len

theorem spanPos (e : M.Edge) (j : Fin (innerCount C e+1)) : 0 < spanLen C e j :=
  (N.edge _).pos

theorem spanSum (e : M.Edge) : ∑ j, spanLen C e j = (M.edge e).len :=
  (Equiv.sum_comp (slot C e) (fun j => (N.edge (C.index ⟨e,j⟩)).len)).trans (sumLength C e)

def chainSlope (t : N.Height) (e : M.Edge) (j : Fin (innerCount C e+1)) :=
  (t (node C e j.succ) - t (node C e j.castSucc)) / spanLen C e j

theorem fineSlope (t : N.Height) (e : M.Edge) (j : Fin (innerCount C e+1)) :
    slope N t (indexOf C e j) =
    if backward C e j then -chainSlope C t e j else chainSlope C t e j := by
  unfold slope chainSlope
  rcases fineEnds C e j with ⟨h,l,r⟩|⟨h,l,r⟩
  · rw [l,r,h]
    rfl
  rw [l,r,h,ite_eq_left rfl,← neg_div,neg_sub]
  rfl

theorem genericChain (t : N.Height) :
    Generic N t ↔ ∀ e j, ∀ n : ℤ, chainSlope C t e j ≠ n := by
  constructor
  · intro h e j
    have u := h (indexOf C e j)
    rw [fineSlope] at u
    split at u
    · simpa only [neg_neg] using nonintNeg u
    exact u
  intro h k
  obtain ⟨e,j,rfl⟩ := eachFine C k
  rw [fineSlope]
  split
  · exact nonintNeg (h e j)
  exact h e j

def chainCeil (t : N.Height) (e : M.Edge) (j : Fin (innerCount C e+1)) :=
  ⌈chainSlope C t e j⌉

def atPoint (x y : X) (m : ℤ) := if y = x then m else 0

def endsAt (x a b : X) (k l : ℤ) := atPoint x a k + atPoint x b (1-l)

omit [MetricSpace X] in
theorem endsFlip (x a b : X) (s : ℝ) (g : ∀ n : ℤ, s ≠ n) :
    endsAt x b a ⌈-s⌉ ⌈-s⌉ = endsAt x a b ⌈s⌉ ⌈s⌉ := by
  have k := ceilPair g
  unfold endsAt atPoint
  split_ifs <;> omega

def edgeEnds (M : Model X) (t : M.Height) (x : X) (e : M.Edge) :=
  endsAt x (M.edge e).src (M.edge e).dst ⌈slope M t e⌉ ⌈slope M t e⌉

theorem genericSum {t : M.Height} (g : Generic M t) (v : M.Vertex) :
    ceilingSum M t v = ∑ e, edgeEnds M t v.val e := by
  apply Finset.sum_congr rfl
  intro e _
  have a := ceilPair (g e)
  simp only [edgeEnds,endsAt,atPoint,Subtype.ext_iff,Model.start,Model.finish]
  split_ifs <;> omega

theorem fineEdge {t : N.Height} (g : Generic N t) (x : X) (e : M.Edge)
    (j : Fin (innerCount C e+1)) :
    edgeEnds N t x (indexOf C e j) =
    endsAt x (node C e j.castSucc).val (node C e j.succ).val
      (chainCeil C t e j) (chainCeil C t e j) := by
  change endsAt x (N.start (indexOf C e j)).val (N.finish (indexOf C e j)).val
    ⌈slope N t (indexOf C e j)⌉ ⌈slope N t (indexOf C e j)⌉ = _
  rw [fineSlope]
  rcases fineEnds C e j with ⟨h,l,r⟩|⟨h,l,r⟩
  · rw [l,r,h]
    rfl
  rw [l,r,h,ite_eq_left rfl]
  exact endsFlip _ _ _ _ ((genericChain C t).mp g e j)

end TropicalRR.Next
