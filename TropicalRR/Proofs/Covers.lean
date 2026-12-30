module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith

public section
namespace TropicalRR
open Set
universe u

theorem singleCoordinate :
  ∀ {I : Type u} [Fintype I] (U : I → Set (I → ℝ)),
    (∀ i j, j ≠ i → ∀ x y : I → ℝ, x ∈ U i → x j ≤ y j →
      (∀ k, k ≠ j → x k = y k) → y ∈ U i) ↔
    (∀ i (x y : I → ℝ), x ∈ U i → x ≤ y → x i = y i → y ∈ U i) := by
  classical
  intro I _ U
  constructor
  · intro H i x y hxy le hi
    suffices ∀ S : Finset I, ∀ z : I → ℝ, x ≤ z → x i = z i →
        (∀ k, k ∉ S → x k = z k) → z ∈ U i from
      this Finset.univ y le hi (by simp)
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro z _ _ hh
      rwa [← show x = z from funext fun k => hh k (by simp)]
    | @insert j S _ ih =>
      intro z hle heq hh
      by_cases ji : j = i
      · subst j
        apply ih z hle heq
        intro k hk
        by_cases h : k = i
        · exact h ▸ heq
        exact hh k (by simp [h,hk])
      let w := Function.update z j (x j)
      have ws : ∀ k, k ≠ j → w k = z k := fun k hk => Function.update_of_ne hk _ _
      apply H i j ji w z
      · apply ih w
        · intro k
          by_cases h : k = j
          · subst k; simp [w]
          rw [ws k h]
          exact hle k
        · rw [ws i (Ne.symm ji),heq]
        · intro k hk
          by_cases h : k = j
          · subst k; simp [w]
          rw [ws k h]
          exact hh k (by simp [h,hk])
      · simpa [w] using hle j
      · exact ws
  · intro H i j ji x y hx hj h
    apply H i x y hx _ (h i (Ne.symm ji))
    intro k
    by_cases hk : k = j
    · subst k; exact hj
    exact (h k hk).le

theorem monotoneCovers :
  ∀ {I : Type u} [Fintype I] [Nonempty I] (U : I → Set (I → ℝ)),
    (∀ i, IsOpen (U i)) →
    (∀ x : I → ℝ, ∃ i, x ∈ U i) →
    (∀ i (x y : I → ℝ), x ∈ U i → x ≤ y → x i = y i → y ∈ U i) →
    let A : Set (I → ℝ) :=
      {x | 0 ≤ x ∧ ∀ i, 0 < x i → x ∈ U i}
    (0 : I → ℝ) ∈ A ∧
    (∀ x ∈ A, ∀ y ∈ A, x ⊔ y ∈ A) ∧
    (∀ R : ℝ, ∃ x ∈ A, ∃ i, R < x i) := by
  classical
  intro I _ _ U op cov mono
  let A : Set (I → ℝ) := {x | 0 ≤ x ∧ ∀ i, 0 < x i → x ∈ U i}
  have zero : (0 : I → ℝ) ∈ A := ⟨le_rfl, by simp⟩
  refine ⟨zero, ?_, ?_⟩
  · intro x hx y hy
    refine ⟨hx.1.trans le_sup_left, fun i hi => ?_⟩
    rcases le_total (y i) (x i) with h|h
    · have e : (x ⊔ y) i = x i := max_eq_left h
      exact mono i x _ (hx.2 i (e ▸ hi)) le_sup_left e.symm
    · have e : (x ⊔ y) i = y i := max_eq_right h
      exact mono i y _ (hy.2 i (e ▸ hi)) le_sup_right e.symm
  intro R
  by_contra! bound
  have sub : A ⊆ Icc 0 (fun _ : I => R) := fun t ht => ⟨ht.1,bound t ht⟩
  have compact : IsCompact (closure A) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal sub isClosed_Icc)
  have total : Continuous (fun t : I → ℝ => ∑ i, t i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  obtain ⟨x,hx,maximal⟩ := compact.exists_isMaxOn ⟨0,subset_closure zero⟩ total.continuousOn
  obtain ⟨i,hi⟩ := cov x
  let shift (r : ℝ) (t : I → ℝ) (j : I) := t j + if j = i then r else 0
  have line : Continuous (fun r => shift r x) := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · simp only [shift, ite_eq_left h]
      exact continuous_const.add continuous_id
    simp only [shift, ite_eq_right h, add_zero]
    exact continuous_const
  have inside : (0 : ℝ) ∈ (fun r => shift r x) ⁻¹' U i := by
    have E : shift 0 x = x := by ext; simp [shift]
    exact show shift 0 x ∈ U i by rwa [E]
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((op i).preimage line).mem_nhds inside)
  obtain ⟨r,hr,hb'⟩ := exists_between hb
  have here : shift r x ∈ U i := hs ⟨ha.trans hr,hb'⟩
  have cont : Continuous (shift r) :=
    continuous_pi fun j => (continuous_apply j).add continuous_const
  have back : shift r x ∈ closure A := by
    apply mem_closure_iff.mpr
    intro W hW w
    obtain ⟨y,⟨hy,wy⟩,ay⟩ := mem_closure_iff.mp hx _
      (((op i).preimage cont).inter (hW.preimage cont)) ⟨here,w⟩
    have le : y ≤ shift r y := by
      intro j
      apply le_add_of_nonneg_right
      split
      · exact hr.le
      exact le_rfl
    refine ⟨shift r y,wy,ay.1.trans le,fun j hj => ?_⟩
    by_cases ji : j = i
    · subst j; exact hy
    have e : y j = shift r y j := by simp [shift,ji]
    exact mono j y _ (ay.2 j (e.symm ▸ hj)) le e
  have h : (∑ j, shift r x j) ≤ ∑ j, x j := maximal back
  simp [shift,Finset.sum_add_distrib] at h
  exact hr.not_ge h

theorem fixedIndex :
  ∀ {I : Type u} [Fintype I] (A : Set (I → ℝ)),
    (∀ R : ℝ, ∃ x ∈ A, ∃ i, R < x i) →
    ∃ i, ∀ R : ℝ, ∃ x ∈ A, R < x i := by
  intro I _ A unb
  by_contra! all
  choose r hr using all
  obtain ⟨R,hR⟩ := (finite_range r).bddAbove
  obtain ⟨x,hx,i,hi⟩ := unb R
  exact hi.not_ge ((hr i x hx).trans (hR (mem_range_self i)))

theorem positiveMaximum :
  ∀ {I : Type u} [Fintype I] (A : Set (I → ℝ)), (0 : I → ℝ) ∈ A →
    (∀ x ∈ A, ∀ y ∈ A, x ⊔ y ∈ A) → (∀ i, ∃ x ∈ A, 0 < x i) →
    ∃ x ∈ A, ∀ i, 0 < x i := by
  classical
  intro I _ A zero join pos
  suffices ∀ S : Finset I, ∃ x ∈ A, ∀ i ∈ S, 0 < x i by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,zero,by simp⟩
  | @insert j S _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    obtain ⟨y,hy,p⟩ := pos j
    refine ⟨x ⊔ y,join _ hx _ hy,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|h'
    · exact p.trans_le (le_max_right _ _)
    exact (h _ h').trans_le (le_max_left _ _)

end TropicalRR
