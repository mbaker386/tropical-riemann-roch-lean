module
public import TropicalRR.Phase06.Cut
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {D : Divisor X} {w : X → T}

theorem raiseTerm {x y : T} (h : x ≠ 0) {L : ℝ} (p : 0 < L) :
    ∃ n : ℤ, x < scalar (L * n) * y := by
  rcases scalarCases x with e|⟨a,rfl⟩
  · exact (h e).elim
  rcases scalarCases y with rfl|⟨b,rfl⟩
  · exact ⟨0,by rw [mul_zero]; exact lt_of_le_of_ne (MinTropical.le_zero _) h⟩
  exact ⟨_,(integerFailure a b L p _).mpr (le_refl _)⟩

theorem alongStar (s : ScalarSolution D w) (S : Star D) (h : w S.center ≠ 0)
    (j : Fin S.n) : w (S.arm j).dst ≠ 0 := by
  intro e
  choose n H using fun i => raiseTerm (y := w (S.arm i).dst) h (S.arm i).pos
  let m (i : Fin S.n) := n i + if i = j then D S.center + 1 - ∑ k, n k else 0
  have b : ∑ i, m i = D S.center + 1 := by simp [m,Finset.sum_add_distrib]
  apply (not_lt.mpr (s S m b.le))
  apply (strictTerm _ _ _ h).mpr
  intro i
  by_cases p : i = j
  · subst i
    rw [e,mul_zero]
    exact lt_of_le_of_ne (MinTropical.le_zero _) h
  simpa only [m,ite_eq_right p,add_zero] using H i

theorem alongModel {M : Model X} (s : ScalarSolution D w) (a : M.Simple) (d : Supports M D)
    {x y : X} (p : Relation.ReflTransGen M.Adj x y) (h : w x ≠ 0) : w y ≠ 0 := by
  induction p with
  | refl => exact h
  | tail _ step ih =>
    have one {r : X} (v : r ∈ M.verts) (u : w r ≠ 0) (k : M.EndAt r) :
        w (arm M k).dst ≠ 0 := by
      obtain ⟨S,rfl,f,A⟩ := exactStar a d v
      obtain ⟨j,rfl⟩ := f.surjective k
      rw [← A]
      exact alongStar s S u j
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step
    · exact one (M.left_mem e) ih ⟨(e,false),rfl⟩
    have u := one (M.right_mem e) ih ⟨(e,true),flipSrc _⟩
    change w (M.edge e).flip.dst ≠ 0 at u
    rwa [flipDst] at u

theorem everywhere (g : IsMetricGraph X) (s : ScalarSolution D w) (nz : w ≠ 0) :
    ∀ y, w y ≠ 0 := by
  obtain ⟨x,h⟩ : ∃ x, w x ≠ 0 := by
    by_contra! p
    exact nz (funext p)
  intro y
  obtain ⟨M,a,b,_⟩ := simpleRefinement g.some (D.support ∪ {x,y})
  have d : Supports M D := fun _ e => b (Finset.mem_union_left _ e)
  exact alongModel s a d (M.connected x (b (by simp)) y (b (by simp))) h

theorem pointSolutions :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    IsEvaluation (pointEvaluation D) ∧
    (∀ w : X → T, w ∈ range (pointEvaluation D) ↔ ScalarSolution D w) ∧
    ∀ w : X → T, ScalarSolution D w → w ≠ 0 → ∀ x, w x ≠ 0 := by
  intro X _ g D
  refine ⟨⟨pointInjective D,?_⟩,scalarImage g D,fun _ => everywhere g⟩
  intro l h
  exact everywhere g ((scalarImage g D _).mp ⟨l,rfl⟩)
    (fun e => h (pointInjective D (e.trans (map_zero _).symm)))

end TropicalRR.After036
