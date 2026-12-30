module
public import TropicalRR.Phase05.Encode
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo Filter
open scoped UniformConvergence Topology

theorem minChange (s a b : ℝ) : |min s a - min s b| ≤ |a-b| := by
  refine (abs_min_sub_min_le_max s a s b).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]

theorem dropsChange {N : ℕ} (a b : ℝ) (t u : Fin (2*N) → ℝ) (s : ℝ) :
    |drops a N t s - drops b N u s| ≤ |a-b| + ∑ j, |t j - u j| := by
  have eq : drops a N t s - drops b N u s =
      (a-b) + ∑ j, (min s (t j) - min s (u j)) := by
    rw [drops,drops,Finset.sum_sub_distrib]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => minChange _ _ _)

theorem valueContinuous (x : X) : Continuous (fun u : X →ᵤ ℝ => UniformFun.toFun u x) :=
  (continuous_apply x).comp UniformFun.uniformContinuous_toFun.continuous

variable [MetricSpace X] (M : Model X) (N : ℕ) (q : X)

def radius (e : M.Edge) := (N:ℝ)*dist (M.edge e).src q

abbrev Params :=
  (∀ e : M.Edge, ↥(Icc (-radius M N q e) (radius M N q e))) ×
    (∀ e : M.Edge, Fin (2*N) → (M.edge e).dom)

def edgeRead (w : Params M N q) (e : M.Edge) (s : ℝ) :=
  drops (w.1 e).val N (fun j => (w.2 e j).val) s

def totalDiv (w : Params M N q) : Divisor X :=
  ∑ e, slotDiv (M.edge e) N (fun j => (w.2 e j).val)

def locator (x : X) : M.Edge := (allArcs M.connected M.cover x).choose

def location (x : X) : ℝ := (allArcs M.connected M.cover x).choose_spec.choose

theorem locate (x : X) : location M x ∈ (M.edge (locator M x)).dom ∧
    (M.edge (locator M x)).run (location M x) = x :=
  (allArcs M.connected M.cover x).choose_spec.choose_spec

def readSection (w : Params M N q) : X →ᵤ ℝ :=
  UniformFun.ofFun (fun x => edgeRead M N q w (locator M x) (location M x))

theorem edgeReadCont (e : M.Edge) (s : ℝ) :
    Continuous (fun w => edgeRead M N q w e s) := by
  unfold edgeRead drops
  fun_prop

theorem readContinuous : Continuous (readSection M N q) := by
  rw [continuous_iff_continuousAt]
  intro v
  apply UniformFun.tendsto_iff_tendstoUniformly.mpr
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let B (e : M.Edge) (w : Params M N q) :=
    |(v.1 e).val - (w.1 e).val| + ∑ j, |(v.2 e j).val - (w.2 e j).val|
  have small : ∀ᶠ w in 𝓝 v, ∀ e, B e w < ε := by
    rw [eventually_all]
    intro e
    have co : Continuous (B e) := by unfold B; fun_prop
    exact co.continuousAt.eventually (gt_mem_nhds (by simpa [B] using hε : B e v < ε))
  refine small.mono (fun w hw x => ?_)
  rw [Real.dist_eq]
  exact (dropsChange (v.1 _).val (w.1 _).val (fun j => (v.2 (locator M x) j).val)
    (fun j => (w.2 (locator M x) j).val) (location M x)).trans_lt (hw (locator M x))

theorem totalContinuous (h : X → ℝ) (c : Continuous h) :
    Continuous (fun w => pair h (totalDiv M N q w)) := by
  simp only [totalDiv,slotDiv,map_sum,map_sub,pairPoint]
  refine continuous_finsetSum _ (fun e _ => Continuous.sub (continuous_finsetSum _ ?_)
    continuous_const)
  intro j _
  exact c.comp ((edgeSegment M e).2.1.comp_continuous
    (show Continuous (fun w : Params M N q => (w.2 e j).val) by fun_prop)
    (fun w => (w.2 e j).property))

end TropicalRR.After026
