module
public import TropicalRR.Phase06.Propagation
public import TropicalRR.Phase05.Unit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {c : Chart X}

theorem leafInequality {w : X → T} (s : ScalarSolution (0 : Divisor X) w)
    {M : Model X} (a : M.Simple) (one : ∀ i j : M.Edge, i = j)
    {x : X} (v : x ∈ M.verts) (k : M.EndAt x) :
    scalar (arm M k).len * w (arm M k).dst ≤ w x := by
  have z : Supports M 0 := supportIff.mpr fun _ _ => rfl
  obtain ⟨S,rfl,f,h⟩ := exactStar a z v
  obtain ⟨j,rfl⟩ := f.surjective k
  have p : (Finset.univ : Finset (Fin S.n)) = {j} := by
    ext i
    have q : i = j := f.injective (by_contra fun n => diffArm M n (one _ _))
    simp [q]
  have e := s S (fun _ => 1) (by rw [p]; simp)
  rw [endpointEval,p,Finset.sum_singleton,h,Int.cast_one,mul_one] at e
  exact e

theorem endpointZero (g : IsMetricGraph X) (h : UnitInterval c)
    {w : X → T} (s : ScalarSolution (0 : Divisor X) w) : w = 0 := by
  obtain ⟨⟨_,path⟩,eq⟩ := oneModel h.1.1 h.2.2 (chartDist g h)
  change _ = oneEdge c _ _ at eq
  subst_vars
  let M : Model X := ⟨oneEdge c h.1.1 h.2.2,path⟩
  let i : M.Edge := ⟨0,M.nonempty⟩
  have one : ∀ i j : M.Edge, i = j := fun i j => Subsingleton.elim (α := Fin 1) i j
  have a : M.Simple := fun _ _ _ => one _ _
  have l := leafInequality s a one (M.left_mem i) ⟨(i,false),rfl⟩
  have r := leafInequality s a one (M.right_mem i) ⟨(i,true),flipSrc _⟩
  change scalar c.len * w c.dst ≤ w c.src at l
  change scalar c.len * w c.flip.dst ≤ w c.dst at r
  rw [flipDst] at r
  by_contra n
  have t := everywhere g s n
  obtain ⟨u,p⟩ := (scalarCases (w c.src)).resolve_left (t _)
  obtain ⟨v,q⟩ := (scalarCases (w c.dst)).resolve_left (t _)
  rw [p,q,scalarProd,scalarLe] at l r
  linarith [c.pos]

theorem intervalH1 :
  ∀ {Z : Type u} [MetricSpace Z] (_g : IsMetricGraph Z) (c : Chart Z), UnitInterval c →
    let _D := point c.src
    Subsingleton (H1 (0 : Divisor Z)) := by
  intro Z _ g c h _
  refine ⟨fun a b => testH1 (D := 0) (fun l => ?_)⟩
  have e : l = 0 := pointInjective 0
    ((endpointZero g h ((scalarImage g 0 _).mp ⟨l,rfl⟩)).trans (map_zero _).symm)
  rw [e]
  rfl

theorem intervalH1Instance :
  ∃ c : Chart (Icc (0 : ℝ) 1), IsMetricGraph (Icc (0 : ℝ) 1) ∧ UnitInterval c ∧
    (∀ t ∈ c.dom, (c.run t).val = t) ∧ Subsingleton (H1 (0 : Divisor (Icc (0 : ℝ) 1))) := by
  obtain ⟨c,g,h,a,_⟩ := intervalInstance
  exact ⟨c,g,h,a,intervalH1 g c h⟩

end TropicalRR.After036
