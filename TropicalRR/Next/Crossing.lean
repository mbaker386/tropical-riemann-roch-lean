module
public import TropicalRR.Next.Constant
public import TropicalRR.Proofs.Interval.Partitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open TropicalRR.Interval

theorem noCross (a b m n u v : ℝ)
    (gap : (b-a)/(m-n) ∉ Ioo u v) :
    (∀ t ∈ Icc u v, a+m*t ≤ b+n*t) ∨ (∀ t ∈ Icc u v, b+n*t ≤ a+m*t) := by
  by_cases eq : m = n
  · subst n
    rcases le_total a b with h|h
    · exact .inl (fun _ _ => add_le_add h le_rfl)
    exact .inr (fun _ _ => add_le_add h le_rfl)
  let x := (b-a)/(m-n)
  have E : x * (m-n) = b-a := div_mul_cancel₀ _ (sub_ne_zero.mpr eq)
  have r : x ≤ u ∨ v ≤ x := by
    by_contra! h
    exact gap h
  rcases le_total m n with h|h <;> rcases r with g|g
  · exact .inl (fun t ht => by nlinarith [mul_nonneg (sub_nonneg.mpr (g.trans ht.1)) (sub_nonneg.mpr h)])
  · exact .inr (fun t ht => by nlinarith [mul_nonneg (sub_nonneg.mpr (ht.2.trans g)) (sub_nonneg.mpr h)])
  · exact .inr (fun t ht => by nlinarith [mul_nonneg (sub_nonneg.mpr (g.trans ht.1)) (sub_nonneg.mpr h)])
  exact .inl (fun t ht => by nlinarith [mul_nonneg (sub_nonneg.mpr (ht.2.trans g)) (sub_nonneg.mpr h)])

theorem minPL (c : Chart X) (f g : X → ℝ) (m n : ℤ)
    (h : LinearEdge f c m) (k : LinearEdge g c n) :
    IntegralPL c.len ((fun x => min (f x) (g x)) ∘ c.run) := by
  apply I01.fromBreaks c.pos {(g c.src - f c.src) / ((m:ℝ)-n)}
  intro a b ha ab hb gap
  have p : Icc a b ⊆ c.dom := Icc_subset_Icc ha hb
  have w := left_mem_Icc.mpr ab.le
  rcases noCross (f c.src) (g c.src) m n a b (gap _ (Finset.mem_singleton_self _)) with e|e
  · refine ⟨m,fun t ht => ?_⟩
    simp only [Function.comp_apply,h t (p ht),h a (p w),k t (p ht),k a (p w),
      min_eq_left (e t ht),min_eq_left (e a w)]
    ring
  refine ⟨n,fun t ht => ?_⟩
  simp only [Function.comp_apply,h t (p ht),h a (p w),k t (p ht),k a (p w),
    min_eq_right (e t ht),min_eq_right (e a w)]
  ring

variable [MetricSpace X]

theorem rationalMin (f g : RationalFunction X) :
    IsRational (fun x => min (f.val x) (g.val x)) := by
  obtain ⟨M,m,n,a,b⟩ := joint f g
  exact assemble M (fun i => minPL _ _ _ _ _ (a i) (b i))

end TropicalRR.Next
