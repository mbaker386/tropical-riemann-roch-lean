module
public import TropicalRR.Phase07.Unit

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable {V : Type u} {E : Type v} {G : Incidence V E} {r : E → Bool}

theorem alongArrow (G : Incidence V E) (r : E → Bool) (b : V → ℝ)
    (h : ∀ x y, G.arrow r x y → b y < b x) : G.Acyclic r := by
  have strict (x y : V) (p : Relation.TransGen (G.arrow r) x y) : b y < b x := by
    induction p with
    | single k => exact h _ _ k
    | tail _ k ih => exact (h _ _ k).trans ih
  exact fun x p => (lt_irrefl _ (strict x x p))

theorem compatibleFraction [Fintype V] (a : G.Acyclic r) :
    ∃ b : V → ℝ, (∀ x, b x ∈ Ico (0:ℝ) 1) ∧ ∀ x y, G.arrow r x y → b y < b x := by
  let D (x : V) := Finset.univ.filter (Relation.TransGen (G.arrow r) x)
  have mem (x y : V) : y ∈ D x ↔ Relation.TransGen (G.arrow r) x y := by simp [D]
  let d : ℝ := Fintype.card V + 1
  have pos : 0 < d := by unfold d; positivity
  refine ⟨fun x => ((D x).card : ℝ) / d,fun x => ?_,fun x y h => ?_⟩
  · have le : ((D x).card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ (D x)
    exact ⟨div_nonneg (Nat.cast_nonneg _) pos.le,(div_lt_one pos).mpr (by unfold d; linarith)⟩
  have proper : D y ⊂ D x := by
    refine ⟨fun z hz => (mem x z).mpr (.head h ((mem y z).mp hz)),?_⟩
    intro bad
    exact a y ((mem y y).mp (bad ((mem x y).mpr (.single h))))
  apply (div_lt_div_iff_of_pos_right pos).mpr
  exact_mod_cast Finset.card_lt_card proper

theorem genericDifference (x y : ℝ) :
    (∀ m : ℤ, y - x ≠ (m : ℝ)) ↔ Int.fract x ≠ Int.fract y := by
  constructor
  · intro h e
    apply h (⌊y⌋-⌊x⌋)
    unfold Int.fract at e
    push_cast
    linarith
  intro h m e
  exact h (by rw [show y = (m:ℝ) + x by linarith,Int.fract_intCast_add])

variable [MetricSpace X] {M : Model X} {t : M.Height}

theorem genericOnUnits (u : UnitLength M) :
    Generic M t ↔ ∀ i, Int.fract (t (M.start i)) ≠ Int.fract (t (M.finish i)) := by
  unfold Generic
  apply forall_congr'
  intro i
  simp only [slope,u i,div_one,genericDifference]

def reverseAt (M : Model X) (t : M.Height) (i : M.Edge) : Bool :=
  decide (Int.fract (t (M.start i)) < Int.fract (t (M.finish i)))

theorem downhill (u : UnitLength M) (k : Generic M t) :
    (incidence M).Acyclic (reverseAt M t) := by
  apply alongArrow _ _ (fun x => Int.fract (t x))
  rintro x y ⟨i,h⟩
  have ne := (genericOnUnits u).mp k i
  rcases lt_or_gt_of_ne ne with l|l
  · simp only [incidence,reverseAt,decide_eq_true l,ite_true,Prod.mk.injEq] at h
    rw [← h.1,← h.2]
    exact l
  simp only [incidence,reverseAt,decide_eq_false l.not_gt,Bool.false_eq_true,ite_false,Prod.mk.injEq] at h
  rw [← h.1,← h.2]
  exact l

end TropicalRR.After044
