module
public import TropicalRR.Phase06.PointDual
public import TropicalRR.Phase06.ModelStars
public import TropicalRR.Next.Complement
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {D : Divisor X}

theorem scalarStrict {a b : ℝ} : scalar a < scalar b ↔ a < b := by
  rw [← not_le,scalarLe,not_le]

theorem strictFinite {I : Type v} (A : Finset I) (f : I → T) {x : T} (h : x ≠ 0) :
    x < ∑ i ∈ A, f i ↔ ∀ i ∈ A, x < f i := by
  induction A using Finset.induction_on with
  | empty => simp [lt_of_le_of_ne (MinTropical.le_zero x) h]
  | @insert i A n ih =>
    rw [Finset.sum_insert n,Finset.forall_mem_insert]
    change x < min (f i) (∑ j ∈ A, f j) ↔ _
    rw [lt_min_iff,ih]

theorem strictTerm (w : X → T) (S : Star D) (n : Fin S.n → ℤ) {t : T} (p : t ≠ 0) :
    t < extend w (endpointTerm S n) ↔
      ∀ i, t < scalar ((S.arm i).len * (n i : ℝ)) * w (S.arm i).dst := by
  rw [endpointEval,strictFinite _ _ p]
  simp only [Finset.mem_univ,forall_const]

theorem integerFailure (a b L : ℝ) (p : 0 < L) (n : ℤ) :
    scalar a < scalar (L * n) * scalar b ↔ 1 - ⌈(b-a)/L⌉ ≤ n := by
  rw [scalarProd,scalarStrict]
  have h : -n < ⌈(b-a)/L⌉ ↔ a < L * n + b := by
    rw [Int.lt_ceil,Int.cast_neg,lt_div_iff₀ p]
    constructor <;> intro q <;> linarith
  rw [← h]
  omega

theorem integralTie (a L : ℝ) (p : 0 < L) (k : ℤ) :
    (scalar a < scalar (L * (-k : ℤ)) * scalar (a+L*k)) = False ∧
    scalar a < scalar (L * (1-k : ℤ)) * scalar (a+L*k) := by
  simp only [integerFailure _ _ _ p,add_sub_cancel_left,mul_div_cancel_left₀ _ p.ne',
    Int.ceil_intCast,eq_iff_iff,iff_false]
  omega

theorem canonicalDirections (g : IsMetricGraph X) {x : X} {n : ℕ} {a : Fin n → Chart X}
    (h : Directions x a) : canonical g x = (n : ℤ) - 2 := by
  obtain ⟨N,_,s,_⟩ := simpleRefinement g.some {x}
  have m : x ∈ N.verts := s (Finset.mem_singleton_self x)
  rw [canonicalAt g N,markValence N N x m,← directionsNumber m h]

theorem scalarCut :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X)
    (S : Star D) (f : X → ℝ),
    (∀ n, (∑ i, n i) ≤ D S.center + 1 →
      extend (tropicalize f) (endpointTerm S n) ≤ scalar (f S.center)) ↔
    (∑ i, ⌈(f (S.arm i).dst - f S.center) / (S.arm i).len⌉) ≤
      (canonical g - D) S.center := by
  intro X _ g D S f
  let c (i : Fin S.n) := ⌈(f (S.arm i).dst - f S.center) / (S.arm i).len⌉
  let m (i : Fin S.n) := 1 - c i
  have u : ∑ i, m i = (S.n : ℤ) - ∑ i, c i := by simp [m,Finset.sum_sub_distrib]
  have fail (n : Fin S.n → ℤ) :
      scalar (f S.center) < extend (tropicalize f) (endpointTerm S n) ↔ m ≤ n := by
    rw [strictTerm _ _ _ (scalarNe _)]
    exact forall_congr' fun i => integerFailure _ _ _ (S.arm i).pos _
  rw [Finsupp.sub_apply,canonicalDirections g S.directions]
  change _ ↔ ∑ i, c i ≤ (S.n : ℤ) - 2 - D S.center
  constructor
  · intro h
    by_contra! k
    exact (fail m).mpr le_rfl |>.not_ge (h m (by omega))
  intro h n q
  by_contra! p
  have v := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (fail n).mp p i)
  omega

end TropicalRR.After036
