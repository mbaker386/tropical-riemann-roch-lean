module
public import TropicalRR.Phase07.Boundary
public import TropicalRR.Phase06.Sides
import Mathlib.Tactic.Linarith

/-! The local implication of the second proof of gluing, before any descent. -/
@[expose] public section
noncomputable section
namespace TropicalRR
open After026 After036 After044 Next Set
open scoped Classical
universe u
variable {X : Type u} [MetricSpace X]

/-- Reuse the actual arms. Only interior points enter the support calculation. -/
def complementaryStar (g : IsMetricGraph X) (D : Divisor X)
    (S : Star (canonical g - D)) : Star D where
  center := S.center
  n := S.n
  pos := S.pos
  arm := S.arm
  directions := S.directions
  meet := S.meet
  clear := by
    rintro i _ ⟨t,ht,rfl⟩
    obtain ⟨nb,d⟩ := S.clear i _ ⟨t,ht,rfl⟩
    refine ⟨nb,?_⟩
    have k := canonicalDirections g (sides (S.directions.1 i).1 ⟨t,ht⟩ nb)
    rw [Finsupp.sub_apply,k] at d
    simpa using d

/-- Integrality gives a nonpositive combined slope, possibly zero. -/
theorem someNonpositive {n : ℕ} (a b : Fin n → ℤ)
    (h : (∑ i, a i) + (∑ i, b i) ≤ (n : ℤ) - 1) : ∃ i, a i + b i ≤ 0 := by
  by_contra! pos
  have one (i : Fin n) : 1 ≤ a i + b i := pos i
  have k := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)
  rw [Finset.sum_add_distrib] at k
  simp at k
  omega

/-- A simple pole paired with an arbitrary assignment regular on every star.
The finite representative, when needed, is used only at points of this star. -/
theorem pairedTip (g : IsMetricGraph X) (D : Divisor X) (S : Star (canonical g - D))
    (w : X → T) (hw : ∀ U : Star D, U.restrict w ∈ U.regular)
    {f : X → ℝ} {m : Fin S.n → ℤ} (hf : S.localData f m)
    (he : (∑ i, m i) = (canonical g - D) S.center + 1) :
    (∑ i, scalar (f (S.arm i).dst) * w (S.arm i).dst) ≤ scalar (f S.center) * w S.center := by
  by_cases hz : w S.center = 0
  · rw [hz,mul_zero]
    exact MinTropical.le_zero _
  let U := complementaryStar g D S
  rcases hw U with z|⟨u,n,hu,l,eq⟩
  · exact (hz (congrFun z ⟨U.center,centerIn U⟩)).elim
  have center : w S.center = scalar (u S.center) := congrFun eq ⟨U.center,centerIn U⟩
  change (∑ i : Fin S.n, n i) ≤ D S.center at l
  rw [Finsupp.sub_apply,canonicalDirections g S.directions] at he
  obtain ⟨i,hi⟩ := someNonpositive m n (by omega)
  have tip : w (S.arm i).dst = scalar (u (S.arm i).dst) := congrFun eq (U.tip i)
  have t := tipBound hu i
  change u (S.arm i).dst ≤ u S.center + (S.arm i).len * (n i : ℝ) at t
  have bound : f (S.arm i).dst + u (S.arm i).dst ≤ f S.center + u S.center := by
    have k : (m i : ℝ) + (n i : ℝ) ≤ 0 := by exact_mod_cast hi
    linarith [tipBound hf i,mul_nonpos_of_nonneg_of_nonpos (S.arm i).pos.le k]
  rw [center,scalarProd]
  by_contra! bad
  have lt := (strictFinite _ _ (scalarNe _)).mp bad i (Finset.mem_univ _)
  rw [tip,scalarProd] at lt
  exact (not_lt_of_ge (scalarLe.mpr bound)) lt

theorem pairedGenerator (g : IsMetricGraph X) (D : Divisor X)
    (w : X → T) (hw : ∀ U : Star D, U.restrict w ∈ U.regular)
    (S : Star (canonical g - D)) (p : S.pairModule) (hp : p.val ∈ S.pairs) :
    extend w (S.delete p) = extend w (S.keep p) := by
  obtain ⟨f,m,h,_,e,b⟩ := hp
  rw [keepFormula]
  change extend w _ = extend w (_ + p.val.2 • _)
  rw [b]
  split
  · rename_i he
    rw [map_add,map_smul,genValue,smul_eq_mul]
    symm
    apply MinTropical.add_eq_left
    rw [tipSum,map_sum]
    simp only [map_smul,genValue,smul_eq_mul,e]
    exact pairedTip g D S w hw h he
  rw [zero_smul,add_zero]

theorem regularEqualizes :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X)
    (D : Divisor X) (w : X → T),
    (∀ S : Star D, S.restrict w ∈ S.regular) →
    After044.equalizesAll (canonical g - D) (extend w) := by
  intro Y _ g E w h S
  apply LinearMap.ext
  rintro ⟨x,hx⟩
  induction hx using Submodule.span_induction with
  | mem x u => exact pairedGenerator g E w h S _ u
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y u v r s =>
    change ((extend w).comp S.delete) (⟨x,u⟩ + ⟨y,v⟩) =
      ((extend w).comp S.keep) (⟨x,u⟩ + ⟨y,v⟩)
    rw [map_add,map_add,r,s]
  | smul t x u r =>
    change ((extend w).comp S.delete) (t • ⟨x,u⟩) = ((extend w).comp S.keep) (t • ⟨x,u⟩)
    rw [map_smul,map_smul,r]

end TropicalRR
