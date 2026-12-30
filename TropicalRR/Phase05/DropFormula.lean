module
public import TropicalRR.Phase05.EdgeSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo TropicalRR.Interval I01
variable {c : Chart X} {N : ℕ}

def piecesMap (c : Chart X) (p : Partition c.len) : (Fin p.n → ℤ) →+ Divisor X where
  toFun := pieceDivisor c p
  map_zero' := by simp [pieceDivisor,contribution]
  map_add' m n := by
    unfold pieceDivisor
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply,contribution,contribution,contribution,Finsupp.single_add,Finsupp.single_add]
    abel

theorem oneDrop (p : Partition c.len) (t : ℝ) (ht : t ∈ c.dom)
    (gap : ∀ i, t ∉ Ioo (p.lo i) (p.hi i)) :
    ∃ m : Fin p.n → ℤ, AffinePieces p m (fun s => min s t) ∧
      piecesMap c p m = point (c.run t) - point c.src := by
  let m : Fin p.n → ℤ := fun i => if p.hi i ≤ t then 1 else 0
  refine ⟨m,?_,?_⟩
  · intro i s hs
    dsimp only [m]
    split
    · rename_i h
      rw [min_eq_left (hs.2.trans h),min_eq_left (hs.1.trans (hs.2.trans h))]
      simp
    rename_i h
    have k : t ≤ p.lo i := le_of_not_gt fun l => gap i ⟨l,lt_of_not_ge h⟩
    rw [min_eq_right k,min_eq_right (k.trans hs.1)]
    simp
  have e := endDiff p (fun s => point (c.run (min s t)))
  rw [min_eq_right ht.2,min_eq_left ht.1] at e
  change (∑ i, contribution (c.run (p.lo i)) (c.run (p.hi i)) (m i)) = _
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i _
  dsimp only [m]
  split
  · rename_i h
    rw [min_eq_left h,min_eq_left ((bounds p i).2.1.le.trans h)]
    rfl
  rename_i h
  have k : t ≤ p.lo i := le_of_not_gt fun l => gap i ⟨l,lt_of_not_ge h⟩
  rw [min_eq_right k,min_eq_right (le_of_not_ge h)]
  simp [contribution]

def slotDiv (c : Chart X) (N : ℕ) (t : Fin (2*N) → ℝ) : Divisor X :=
  (∑ j, point (c.run (t j))) - padded c N

theorem baseSum (c : Chart X) (N : ℕ) :
    contribution c.src c.dst (-(N:ℤ)) - ∑ _ : Fin (2*N), point c.src = -padded c N := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← natCast_zsmul]
  simp only [contribution,point,Finsupp.smul_single,smul_eq_mul,mul_one,padded,
    Finsupp.single_neg, two_mul,Nat.cast_add,Finsupp.single_add]
  abel

theorem dropsDiv (a : ℝ) (t : Fin (2*N) → ℝ) (ht : ∀ j, t j ∈ c.dom) :
    HasPieceDivisor c (drops a N t) (slotDiv c N t) := by
  let S : Finset ℝ := insert 0 (insert c.len (Finset.univ.image t))
  have r (s : ℝ) (hs : s ∈ S) : s ∈ c.dom := by
    rcases Finset.mem_insert.mp hs with rfl|h
    · exact zeroDom _
    rcases Finset.mem_insert.mp h with rfl|k
    · exact lenDom _
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp k
    exact ht j
  obtain ⟨p,_,gap⟩ := sortMarks c.pos S (by simp [S]) (by simp [S]) r
  have g (j : Fin (2*N)) (i) : t j ∉ Ioo (p.lo i) (p.hi i) :=
    fun h => gap i _ h (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)))
  choose m A d using fun j => oneDrop p (t j) (ht j) (g j)
  refine ⟨p,(fun _ => -(N:ℤ)) + ∑ j, m j,?_,?_⟩
  · intro i s hs
    have e (j) : min s (t j) = min (p.lo i) (t j) + (m j i:ℝ) * (s - p.lo i) := A j i s hs
    simp only [drops,Pi.add_apply,Finset.sum_apply,Int.cast_add,Int.cast_neg,Int.cast_natCast,
      Int.cast_sum,e,Finset.sum_add_distrib,← Finset.sum_mul]
    ring
  change piecesMap c p _ = _
  rw [map_add,map_sum]
  simp only [d,Finset.sum_sub_distrib]
  change pieceDivisor c p (fun _ => -(N:ℤ)) + _ = _
  rw [constantPieces,slotDiv,sub_eq_add_neg _ (padded c N),← baseSum c N]
  abel

end TropicalRR.After026
