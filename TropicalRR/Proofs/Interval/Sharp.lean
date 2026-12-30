module
public import TropicalRR.Proofs.Interval.Corner
public import TropicalRR.Proofs.Interval.Concavity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace TropicalRR
open Set TropicalRR.Interval
universe u

namespace I01
variable {L a b : ℝ}

theorem integerLine (hL : 0 < L) (h : ∃ z : ℤ, secant L a b = (z : ℝ)) :
    knot L a b = 0 ∧ ⌈secant L a b⌉ = ⌊secant L a b⌋ ∧
    ∀ y, sharp L a b y = a + secant L a b * y := by
  obtain ⟨m,hm⟩ := h
  have e := secant_mul (a := a) (b := b) hL
  rw [hm] at e
  simp only [knot,sharp,Int.ceil_neg,hm,Int.floor_intCast,Int.ceil_intCast,
    Int.cast_neg,sub_self,mul_zero,true_and]
  intro y
  exact min_eq_left (by linarith)

theorem nonintegerLines (hL : 0 < L) (h : ¬∃ z : ℤ, secant L a b = (z : ℝ)) :
    let s := secant L a b
    let z := knot L a b
    z ∈ Ioo 0 L ∧ ⌈s⌉ = ⌊s⌋+1 ∧
    (∀ y ≤ z, sharp L a b y = a + (⌈s⌉ : ℝ)*y) ∧
    (∀ y ≥ z, sharp L a b y = b + (⌊s⌋ : ℝ)*(y-L)) := by
  let s := secant L a b
  have lower : (⌊s⌋ : ℝ) < s :=
    lt_of_le_of_ne (Int.floor_le s) (fun e => h ⟨_,e.symm⟩)
  have upper := Int.lt_floor_add_one s
  have ce : ⌈s⌉ = ⌊s⌋+1 := by
    rw [Int.ceil_eq_iff,Int.cast_add,Int.cast_one]
    exact ⟨by linarith,upper.le⟩
  have hz : knot L a b ∈ Ioo 0 L := by
    change L*(s-(⌊s⌋ : ℝ)) ∈ Ioo 0 L
    exact ⟨mul_pos hL (sub_pos.mpr lower), mul_lt_of_lt_one_right hL (by linarith)⟩
  have sl : s*L = b-a := secant_mul hL
  have diff (y : ℝ) :
      a + (⌈s⌉ : ℝ)*y - (b + (⌈-s⌉ : ℝ)*(L-y)) = y - knot L a b := by
    rw [ce,Int.ceil_neg,Int.cast_neg,Int.cast_add,Int.cast_one]
    change _ = y-L*(s-(⌊s⌋ : ℝ))
    linarith only [sl]
  refine ⟨hz,ce,?_,?_⟩
  · intro y hy
    exact min_eq_left (sub_nonpos.mp ((diff y).trans_le (sub_nonpos.mpr hy)))
  · intro y hy
    have le := sub_nonneg.mp ((diff y).symm ▸ sub_nonneg.mpr hy :
      0 ≤ a + (⌈s⌉ : ℝ)*y - (b + (⌈-s⌉ : ℝ)*(L-y)))
    change min (a+(⌈s⌉ : ℝ)*y) (b+(⌈-s⌉ : ℝ)*(L-y)) = b+(⌊s⌋ : ℝ)*(y-L)
    rw [min_eq_right le,Int.ceil_neg,Int.cast_neg]
    ring

/-- In the affine case use an auxiliary interior cut with equal slopes.
The actual knot is then zero, outside the open interval. -/
theorem twoLines (hL : 0 < L) (a b : ℝ) :
    let s := secant L a b
    ∃ z ∈ Ioo 0 L,
      (∀ y ≤ z, sharp L a b y = a + (⌈s⌉ : ℝ)*y) ∧
      (∀ y ≥ z, sharp L a b y = b + (⌊s⌋ : ℝ)*(y-L)) ∧
      ((¬ ∃ m : ℤ, s = (m : ℝ)) → z = knot L a b) := by
  by_cases h : ∃ m : ℤ, secant L a b = (m : ℝ)
  · obtain ⟨_,_,line⟩ := integerLine hL h
    refine ⟨L/2,⟨by linarith,by linarith⟩,?_,?_,fun hn => (hn h).elim⟩
    · intro y _
      obtain ⟨m,hm⟩ := h
      rw [line y,hm,Int.ceil_intCast]
    · intro y _
      obtain ⟨m,hm⟩ := h
      have e := secant_mul (a := a) (b := b) hL
      rw [hm] at e
      rw [line y,hm,Int.floor_intCast]
      linarith
  · obtain ⟨hz,_,l,r⟩ := nonintegerLines hL h
    exact ⟨_,hz,l,r,fun _ => rfl⟩

end I01
open I01

theorem sharpInterpolation :
  ∀ (L a b : ℝ), 0 < L →
    let f := sharp L a b
    let s := secant L a b
    ConcaveExtension L a b f ∧
    rightOut L f 0 ⌈s⌉ ∧ leftOut L f L ⌈-s⌉ ∧
    (∀ x ∈ Ioo 0 L, ∀ n, InteriorCoeff L f x n ↔
      n = if x = knot L a b then 1 else 0) ∧
    ((∃ z : ℤ, s = (z : ℝ)) → ∀ x ∈ Icc 0 L, f x = a + s*x) ∧
    ((¬ ∃ z : ℤ, s = (z : ℝ)) → knot L a b ∈ Ioo 0 L ∧
      leftOut L f (knot L a b) (-⌈s⌉) ∧ rightOut L f (knot L a b) ⌊s⌋) ∧
    ∀ g, ConcaveExtension L a b g →
      (∃ m n, rightOut L g 0 m ∧ leftOut L g L n ∧ ⌈s⌉ ≤ m ∧ ⌈-s⌉ ≤ n) ∧
      (∀ m n, rightOut L g 0 m → leftOut L g L n → ⌈s⌉ ≤ m ∧ ⌈-s⌉ ≤ n) ∧
      (∀ x ∈ Ioo 0 L, ∃ k, InteriorCoeff L g x k ∧ 0 ≤ k) := by
  intro L a b hL
  let f := sharp L a b
  let s := secant L a b
  obtain ⟨z,hz,l,r,loc⟩ := twoLines hL a b
  have e0 : f 0 = a := by unfold f; rw [l 0 hz.1.le,mul_zero,add_zero]
  have eL : f L = b := by unfold f; rw [r L hz.2.le,sub_self,mul_zero,add_zero]
  have u : ∀ y ∈ Icc 0 z, f y = f 0 + (⌈s⌉ : ℝ)*(y-0) := by
    intro y hy
    rw [e0,sub_zero]
    exact l y hy.2
  have v : ∀ y ∈ Icc z L, f y = f z + (⌊s⌋ : ℝ)*(y-z) := by
    intro y hy
    unfold f
    rw [r y hy.1,r z le_rfl]
    unfold s
    ring
  refine ⟨⟨e0,eL,cornerPL hz u v,minimumLines _ _ _ _⟩,
    affineRight le_rfl hz.2.le u ⟨le_rfl,hz.1⟩,?_,?_,?_,?_,?_⟩
  · rw [Int.ceil_neg]
    exact affineLeft hz.1.le le_rfl v ⟨hz.2,le_rfl⟩
  · intro x hx n
    rw [cornerCoeff hz u v hx n]
    by_cases h : ∃ m : ℤ, secant L a b = (m : ℝ)
    · obtain ⟨h₀,he,_⟩ := integerLine hL h
      simp [s,h₀,he,hx.1.ne']
    · obtain ⟨_,he,_⟩ := nonintegerLines hL h
      simp [s,loc h,he]
  · exact fun h y _ => (integerLine hL h).2.2 y
  · intro h
    rw [← loc h]
    exact ⟨hz,affineLeft le_rfl hz.2.le u ⟨hz.1,le_rfl⟩,
      affineRight hz.1.le le_rfl v ⟨le_rfl,hz.2⟩⟩
  · intro g hg
    obtain ⟨m,hr⟩ := hasRight hg.2.2.1 (show (0 : ℝ) ∈ Ico 0 L from ⟨le_rfl,hL⟩)
    obtain ⟨n,hl⟩ := hasLeft hg.2.2.1 (show L ∈ Ioc 0 L from ⟨hL,le_rfl⟩)
    exact ⟨⟨m,n,hr,hl,compareEnds hL hg m n hr hl⟩,compareEnds hL hg,
      fun _ hx => interiorNonneg hg hx⟩

end TropicalRR
