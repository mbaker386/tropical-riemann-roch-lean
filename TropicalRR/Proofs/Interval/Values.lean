module
public import TropicalRR.Proofs.Interval.Germs
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.I01
open Set TropicalRR.Interval
open scoped Classical

/-- Outgoing slopes, with value zero for a missing direction.
The choice is used only through uniqueness or absence. -/
def leftVal (L : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℤ :=
  if h : ∃ k, leftOut L f t k then h.choose else 0
def rightVal (L : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℤ :=
  if h : ∃ k, rightOut L f t k then h.choose else 0

variable {L x : ℝ} {f : ℝ → ℝ} {k : ℤ}

theorem leftVal_eq (h : leftOut L f x k) : leftVal L f x = k := by
  have w : ∃ n, leftOut L f x n := ⟨k,h⟩
  rw [leftVal,dite_eq_left w]
  exact uniqueLeft w.choose_spec h

theorem rightVal_eq (h : rightOut L f x k) : rightVal L f x = k := by
  have w : ∃ n, rightOut L f x n := ⟨k,h⟩
  rw [rightVal,dite_eq_left w]
  exact uniqueRight w.choose_spec h

theorem leftAt (h : IntegralPL L f) (hx : x ∈ Ioc 0 L) : leftOut L f x (leftVal L f x) := by
  obtain ⟨k,e⟩ := hasLeft h hx
  rwa [leftVal_eq e]

theorem rightAt (h : IntegralPL L f) (hx : x ∈ Ico 0 L) : rightOut L f x (rightVal L f x) := by
  obtain ⟨k,e⟩ := hasRight h hx
  rwa [rightVal_eq e]

theorem leftZero (L : ℝ) (f : ℝ → ℝ) : leftVal L f 0 = 0 := by
  unfold leftVal
  apply dite_eq_right
  rintro ⟨k,r,hr,_,le,_⟩
  exact hr.not_ge le

theorem rightEnd (L : ℝ) (f : ℝ → ℝ) : rightVal L f L = 0 := by
  unfold rightVal
  apply dite_eq_right
  rintro ⟨k,r,hr,_,le,_⟩
  linarith

variable {p : Partition L} {m : Fin p.n → ℤ}

theorem leftSum (h : AffinePieces p m f) (hx : x ∈ Icc 0 L) :
    (∑ i, if x ∈ Ioc (p.lo i) (p.hi i) then m i else 0) = -leftVal L f x := by
  rcases hx.1.eq_or_lt with e|e
  · subst x
    rw [leftZero,neg_zero]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun w => w.1.not_ge (bounds p i).1)
  obtain ⟨i,hi⟩ := findLeft p (show x ∈ Ioc 0 L from ⟨e,hx.2⟩)
  rw [leftVal_eq (pieceLeft h hi),neg_neg,Finset.sum_eq_single i,ite_eq_left hi]
  · intro j _ hj
    apply ite_eq_right
    intro hjx
    rcases lt_or_gt_of_ne hj with a|a
    · exact hi.1.not_ge (hjx.2.trans (ordered a))
    · exact hjx.1.not_ge (hi.2.trans (ordered a))
  · exact fun bad => (bad (Finset.mem_univ _)).elim

theorem rightSum (h : AffinePieces p m f) (hx : x ∈ Icc 0 L) :
    (∑ i, if x ∈ Ico (p.lo i) (p.hi i) then m i else 0) = rightVal L f x := by
  rcases hx.2.eq_or_lt with e|e
  · subst x
    rw [rightEnd]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun w => w.2.not_ge (bounds p i).2.2)
  obtain ⟨i,hi⟩ := findRight p (show x ∈ Ico 0 L from ⟨hx.1,e⟩)
  rw [rightVal_eq (pieceRight h hi),Finset.sum_eq_single i,ite_eq_left hi]
  · intro j _ hj
    apply ite_eq_right
    intro hjx
    rcases lt_or_gt_of_ne hj with a|a
    · exact hjx.2.not_ge ((ordered a).trans hi.1)
    · exact hi.2.not_ge ((ordered a).trans hjx.1)
  · exact fun bad => (bad (Finset.mem_univ _)).elim

end TropicalRR.I01
