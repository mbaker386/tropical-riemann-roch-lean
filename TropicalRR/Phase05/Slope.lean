module
public import TropicalRR.Phase05.PairData
public import TropicalRR.Next.Rank
public import TropicalRR.Next.Divisor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo

def mass (p : X → Prop) : Divisor X →+ ℤ := Finsupp.degree.comp (Finsupp.filterAddHom p)

theorem massPoint (p : X → Prop) (x : X) (n : ℤ) :
    mass p (Finsupp.single x n) = if p x then n else 0 := by
  change degree ((Finsupp.single x n).filter p) = _
  by_cases h : p x <;> simp [degree,h]

theorem massBound (p : X → Prop) (D : Divisor X) :
    mass p D ≤ degree (positivePart D) := by
  apply degreeMono
  intro x
  change D.filter p x ≤ positivePart D x
  by_cases h : p x <;> simp [pp,h]

theorem massPos {D : Divisor X} (p : X → Prop) (h : Effective D) : 0 ≤ mass p D := by
  apply degreeNonneg
  intro x
  change 0 ≤ D.filter p x
  by_cases a : p x
  · simpa only [Finsupp.filter_apply_pos _ _ a] using (show 0 ≤ D x from h x)
  simp [a]

theorem crossValue (a b : ℝ) (m : ℤ) (p : 0 < b) :
    ((if a + m*b < a + m*b/2 then m else 0) -
      (if a < a + m*b/2 then m else 0)) = -|m| := by
  rcases lt_trichotomy m 0 with n|rfl|n
  · have w : (m : ℝ)*b < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast n) p
    rw [abs_of_neg n]
    split_ifs <;> linarith
  · simp
  have w : 0 < (m : ℝ)*b := mul_pos (by exact_mod_cast n) p
  rw [abs_of_pos n]
  split_ifs <;> linarith

theorem noGain (a b t : ℝ) (m : ℤ) (p : 0 < b) :
    (if a + m*b < t then m else 0) - (if a < t then m else 0) ≤ 0 := by
  split_ifs with h k
  · simp
  · rw [sub_zero]
    exact_mod_cast nonpos_of_mul_nonpos_left (show (m:ℝ)*b ≤ 0 by linarith) p
  · have n : 0 ≤ m := by
      exact_mod_cast nonneg_of_mul_nonneg_left (show 0 ≤ (m:ℝ)*b by linarith) p
    omega
  simp

variable [MetricSpace X] {D : Divisor X} {f : RationalFunction X}

theorem affineBound (hf : FiniteSection D f) {M : Model X} {m : M.Edge → ℤ}
    (A : AffineOnModel M f.val m) (e : M.Edge) : |m e| ≤ degree (positivePart D) := by
  let t := f.val (M.edge e).src + m e * (M.edge e).len / 2
  let p := fun x => f.val x < t
  let v := fun i => mass p (contribution (M.edge i).src (M.edge i).dst (m i))
  have formula (i : M.Edge) :
      v i = (if f.val (M.edge i).src + m i * (M.edge i).len < t then m i else 0) -
        (if f.val (M.edge i).src < t then m i else 0) := by
    unfold v contribution
    rw [map_sub,massPoint,massPoint]
    simp only [p,Chart.dst,A i _ (lenDom _)]
  have hit : v e = -|m e| := (formula e).trans (crossValue _ _ _ (M.edge e).pos)
  have all (i : M.Edge) : v i ≤ 0 := (formula i).trans_le (noGain _ _ _ _ (M.edge i).pos)
  have rest := Finset.sum_nonpos (s := Finset.univ.erase e) (f := v) (fun i _ => all i)
  have tot := Finset.add_sum_erase Finset.univ v (Finset.mem_univ e)
  have ok := massPos p hf
  rw [map_add,principalEq f A,divOn,map_sum] at ok
  change 0 ≤ mass p D + ∑ i, v i at ok
  have b := massBound p D
  omega

theorem everySlope (hf : FiniteSection D f) (c : Chart X) (h : Segment c)
    (m : ℤ) (w : HasOutgoing f.val c m) : |m| ≤ degree (positivePart D) := by
  obtain ⟨M,v,k,A⟩ := affineAt f c.src
  obtain ⟨i,e⟩ := germFind v c h rfl
  have q := ((individualSlopes f c h).2 _ (armSegment i) e m).mp w
  rw [outUnique q (outgoingAffine A _ i)]
  unfold outOn
  split
  · rw [abs_neg]; exact affineBound hf A _
  exact affineBound hf A _

end TropicalRR.After026
