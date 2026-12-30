module
public import TropicalRR.Next.Complement
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open Filter Topology

theorem ceilLower {x y : ℝ} (h : (⌈x⌉ : ℝ) - 1 < y) : ⌈x⌉ ≤ ⌈y⌉ := by
  have a : ⌈x⌉ - 1 < ⌈y⌉ := Int.lt_ceil.mpr (by simpa using h)
  omega

theorem noNewInteger {a r : ℝ} (l : (⌈a⌉ : ℝ) - 1 < r) (h : r < (⌊a⌋ : ℝ) + 1)
    (m : ℤ) (e : r = m) : r = a := by
  subst r
  have k := ceilLower l
  rw [Int.ceil_intCast] at k
  have j : m < ⌊a⌋ + 1 := by exact_mod_cast h
  exact le_antisymm ((Int.cast_le.mpr (show m ≤ ⌊a⌋ by omega)).trans (Int.floor_le a))
    ((Int.le_ceil a).trans (Int.cast_le.mpr k))

theorem perturb :
  ∀ {I : Type u} [Fintype I] (a d : I → ℝ) (δ : ℝ), 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∀ i,
      let r := a i + ε * d i
      ⌈a i⌉ ≤ ⌈r⌉ ∧ |r - a i| < 1 ∧
      ((∀ n : ℤ, a i ≠ (n : ℝ)) →
        ⌊a i⌋ < r ∧ r < ⌈a i⌉ ∧ ⌈r⌉ = ⌈a i⌉) ∧
      (d i ≠ 0 → ∀ n : ℤ, r ≠ (n : ℝ)) := by
  intro I _ a d δ p
  let r := fun (i : I) (ε : ℝ) => a i + ε * d i
  have u : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      (⌈a i⌉ : ℝ) - 1 < r i ε ∧ r i ε < (⌊a i⌋ : ℝ) + 1 := by
    apply eventually_all.mpr
    intro i
    have c : Continuous (r i) := continuous_const.add (continuous_id.mul continuous_const)
    have t : Tendsto (r i) (𝓝[>] (0 : ℝ)) (𝓝 (a i)) := by
      simpa [r] using (c.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    exact (t.eventually_const_lt (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))).and
      (t.eventually_lt_const (Int.lt_floor_add_one _))
  obtain ⟨ε,⟨pos,lt⟩,w⟩ := (Eventually.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT p)) u).exists
  refine ⟨ε,pos,lt,fun i => ?_⟩
  obtain ⟨l,h⟩ := w i
  change ⌈a i⌉ ≤ ⌈r i ε⌉ ∧ |r i ε - a i| < 1 ∧ _ ∧ _
  refine ⟨ceilLower l,abs_lt.mpr ⟨?_,?_⟩,?_,?_⟩
  · linarith [Int.le_ceil (a i)]
  · linarith [Int.floor_le (a i)]
  · intro n
    have k := (Int.ceil_eq_floor_add_one_iff_notMem (a i)).mpr (by
      rintro ⟨m,e⟩
      exact n m e.symm)
    have j : (⌈a i⌉ : ℝ) = (⌊a i⌋ : ℝ) + 1 := by exact_mod_cast k
    have high : r i ε < ⌈a i⌉ := h.trans_eq j.symm
    exact ⟨by linarith,high,Int.ceil_eq_iff.mpr ⟨l,high.le⟩⟩
  intro ne m e
  have k := noNewInteger l h m e
  exact mul_ne_zero pos.ne' ne (add_eq_left.mp k)

theorem different (I : Type u) [Fintype I] : ∃ d : I → ℝ, Function.Injective d := by
  let e := Fintype.equivFin I
  refine ⟨fun i => ((e i).val : ℝ),fun _ _ h => e.injective (Fin.ext ?_)⟩
  exact Nat.cast_injective (R := ℝ) h

end TropicalRR.Next
