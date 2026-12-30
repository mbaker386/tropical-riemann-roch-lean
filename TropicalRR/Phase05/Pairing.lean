module
public import TropicalRR.Phase05.UniformBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

def pair (h : X → ℝ) : Divisor X →+ ℝ :=
  Finsupp.liftAddHom (fun x => {
    toFun := fun n : ℤ => (n:ℝ) * h x
    map_zero' := by simp
    map_add' := by intro a b; simp [add_mul] })

theorem pairEq (h : X → ℝ) (D : Divisor X) : pair h D = integrate D h := rfl

theorem pairSingle (h : X → ℝ) (x : X) (n : ℤ) :
    pair h (Finsupp.single x n) = (n:ℝ) * h x := by
  simp [pair]

theorem pairPoint (h : X → ℝ) (x : X) : pair h (point x) = h x := by
  rw [point,pairSingle,Int.cast_one,one_mul]

theorem pairPos {D : Divisor X} (d : Effective D) (h : X → ℝ) (a : ∀ x, 0 ≤ h x) :
    0 ≤ pair h D := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (by exact_mod_cast (show 0 ≤ D x from d x)) (a x)

theorem effectiveTests [MetricSpace X] (D : Divisor X) :
    Effective D ↔ ∀ h : X → ℝ, Continuous h → (∀ x, 0 ≤ h x) → 0 ≤ pair h D := by
  refine ⟨fun d h _ a => pairPos d h a,?_⟩
  intro H x
  change 0 ≤ D x
  by_contra! bad
  have m := Finsupp.mem_support_iff.mpr bad.ne
  let h (z : X) := ∏ y ∈ D.support.erase x, dist z y
  have c : Continuous h := by unfold h; fun_prop
  have pos (z : X) : 0 ≤ h z := Finset.prod_nonneg (fun _ _ => dist_nonneg)
  have strict : 0 < h x := Finset.prod_pos fun y hy =>
    dist_pos.mpr (Finset.mem_erase.mp hy).1.symm
  have e := H h c pos
  change 0 ≤ ∑ y ∈ D.support, (D y:ℝ)*h y at e
  rw [Finset.sum_eq_single_of_mem x m] at e
  · exact (mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr bad) strict).not_ge e
  intro y hy ne
  have z : h y = 0 := Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne,hy⟩) (dist_self _)
  rw [z,mul_zero]

theorem pointNonneg (x : X) : Effective (point x) := by
  intro y
  change 0 ≤ Finsupp.single x (1:ℤ) y
  rw [Finsupp.single_apply]
  split <;> simp

theorem pointDegree (x : X) : degree (point x) = 1 := Finsupp.degree_single _ _

theorem removePoint {D : Divisor X} {x : X} (d : Effective D) (h : 0 < D x) :
    Effective (D - point x) := by
  apply sub_nonneg.mpr
  intro y
  rw [point,Finsupp.single_apply]
  split
  · subst y; omega
  exact d y

theorem enumerate {D : Divisor X} (d : Effective D) {k : ℕ} (h : degree D = k) :
    ∃ p : Fin k → X, D = ∑ i, point (p i) := by
  induction k generalizing D with
  | zero =>
    exact ⟨Fin.elim0,by simpa only [Finset.univ_eq_empty,Finset.sum_empty] using zeroDegree d h⟩
  | succ k ih =>
    have ex : D.support.Nonempty := by
      by_contra n
      have e := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp n)
      rw [e,degree,map_zero] at h
      omega
    obtain ⟨x,hx⟩ := ex
    have b := (show 0 ≤ D x from d x).lt_of_ne (Finsupp.mem_support_iff.mp hx).symm
    obtain ⟨p,u⟩ := ih (removePoint d b) (by rw [degreeSub,pointDegree]; omega)
    refine ⟨Fin.cons x p,?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,← u,add_sub_cancel]

end TropicalRR.After026
