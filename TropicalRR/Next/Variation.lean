module
public import TropicalRR.Heights
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set
open scoped Classical
universe u v
variable {X : Type u}

variable {n : ℕ}

theorem alongSum {A : Type v} [AddCommGroup A] (a : Fin (n+1) → A) :
    (∑ i : Fin n, (a i.castSucc - a i.succ)) = a 0 - a (Fin.last n) := by
  have h := (Fin.sum_univ_succ a).symm.trans (Fin.sum_univ_castSucc a)
  rw [Finset.sum_sub_distrib,sub_eq_sub_iff_add_eq_add]
  exact h.symm

theorem firstDrop (a : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    a 0 - a i ≤ ∑ k : Fin n, max (a k.castSucc - a k.succ) 0 := by
  let f := fun j => a (min j i)
  have u : f 0 = a 0 := congrArg a (min_eq_left (Fin.zero_le _))
  have v : f (Fin.last n) = a i := congrArg a (min_eq_right (Fin.le_last _))
  rw [← u,← v,← alongSum f]
  apply Finset.sum_le_sum
  intro k _
  rcases le_total k.succ i with h|h
  · rw [show f k.castSucc = a k.castSucc from congrArg a (min_eq_left (Fin.castSucc_lt_succ.le.trans h)),
        show f k.succ = a k.succ from congrArg a (min_eq_left h)]
    exact le_max_left _ _
  by_cases q : i = k.succ
  · subst i
    simp [f,min_eq_left Fin.castSucc_lt_succ.le]
  have j : i ≤ k.castSucc := Nat.lt_succ_iff.mp (show i.val < k.val+1 from (show i < k.succ from lt_of_le_of_ne h q))
  simp [f,min_eq_right h,min_eq_right j]

theorem lastDrop (a : Fin (n+1) → ℤ) (i : Fin (n+1)) :
    a i - a (Fin.last n) ≤ ∑ k : Fin n, max (a k.castSucc - a k.succ) 0 := by
  let f := fun j => a (max j i)
  have u : f 0 = a i := congrArg a (max_eq_right (Fin.zero_le _))
  have v : f (Fin.last n) = a (Fin.last n) := congrArg a (max_eq_left (Fin.le_last _))
  rw [← u,← v,← alongSum f]
  apply Finset.sum_le_sum
  intro k _
  by_cases j : i ≤ k.castSucc
  · simp [f,max_eq_left j,max_eq_left (j.trans Fin.castSucc_lt_succ.le)]
  have h : k.succ ≤ i := show k.val + 1 ≤ i.val from lt_of_not_ge j
  simp [f,max_eq_right (le_of_not_ge j),max_eq_right h]

theorem positiveVariation :
  ∀ (n : ℕ) (a : Fin (n+1) → ℤ) (c : ℤ), (∃ i, a i ≤ c) → (∃ j, c ≤ a j) →
    max (a 0 - c) 0 + max (c - a (Fin.last n)) 0 ≤
      ∑ i : Fin n, max (a i.castSucc - a i.succ) 0 := by
  rintro n a c ⟨i,l⟩ ⟨j,r⟩
  let p := fun k => max (a k - c) 0
  let q := fun k => min (a k) c
  have d := firstDrop p i
  have e := lastDrop q j
  rw [show p i = 0 from max_eq_right (sub_nonpos.mpr l),sub_zero] at d
  rw [show q j = c from min_eq_right r] at e
  rw [show max (c - a (Fin.last n)) 0 = c - q (Fin.last n) by unfold q; omega]
  refine (add_le_add d e).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  unfold p q
  omega

end TropicalRR.Next
