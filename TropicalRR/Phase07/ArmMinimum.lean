module
public import TropicalRR.Phase07.AffineArms
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open TropicalRR.Interval I01
variable {L : ℝ} {f g : ℝ → ℝ}

theorem betweenForm {p : Partition L} {m : Fin p.n → ℤ} (h : AffinePieces p m f)
    {a b : ℝ} (ha : 0 ≤ a) (lt : a < b) (hb : b ≤ L) (gap : ∀ i, p.x i ∉ Ioo a b) :
    ∃ i, ∀ t ∈ Icc a b, f t = (f (p.lo i) - m i * p.lo i) + m i * t := by
  obtain ⟨i,u,v⟩ := findRight p (show a ∈ Ico 0 L from ⟨ha,lt.trans_le hb⟩)
  have r : b ≤ p.hi i := le_of_not_gt (fun k => gap i.succ ⟨v,k⟩)
  refine ⟨i,fun t ht => ?_⟩
  rw [h i t (Icc_subset_Icc u r ht)]
  ring

theorem minPieces (pos : 0 < L) (h : IntegralPL L f) (k : IntegralPL L g) :
    IntegralPL L (fun t => min (f t) (g t)) := by
  obtain ⟨p,m,h⟩ := h
  obtain ⟨q,n,k⟩ := k
  let A i := f (p.lo i) - m i * p.lo i
  let B j := g (q.lo j) - n j * q.lo j
  let cross (x : Fin p.n × Fin q.n) := (B x.2 - A x.1) / ((m x.1 : ℝ) - n x.2)
  apply fromBreaks pos ((Finset.univ.image p.x ∪ Finset.univ.image q.x) ∪ Finset.univ.image cross)
  intro a b ha lt hb gap
  obtain ⟨i,hi⟩ := betweenForm h ha lt hb (fun i =>
    gap _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
  obtain ⟨j,hj⟩ := betweenForm k ha lt hb (fun j =>
    gap _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
  have d : cross (i,j) ∉ Ioo a b :=
    gap _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i,j))))
  change ∀ t ∈ Icc a b, f t = A i + m i * t at hi
  change ∀ t ∈ Icc a b, g t = B j + n j * t at hj
  have l := left_mem_Icc.mpr lt.le
  rcases noCross (A i) (B j) (m i) (n j) a b d with r|r
  · refine ⟨m i,fun t ht => ?_⟩
    rw [hi t ht,hj t ht,hi a l,hj a l,min_eq_left (r t ht),min_eq_left (r a l)]
    ring
  refine ⟨n j,fun t ht => ?_⟩
  rw [hi t ht,hj t ht,hi a l,hj a l,min_eq_right (r t ht),min_eq_right (r a l)]
  ring

theorem armOut {c : Chart X} {f : X → ℝ} (h : IntegralPL c.len (f ∘ c.run)) :
    HasOutgoing f c (rightVal c.len (f ∘ c.run) 0) := by
  obtain ⟨r,p,_,a,b⟩ := rightAt h ⟨le_rfl,c.pos⟩
  rw [zero_add] at a
  exact ⟨r,p,a,fun t ht => by simpa only [zero_add,Function.comp_apply,Chart.src] using b t ht⟩

theorem minConcavity (h : ConcaveOn ℝ (Icc 0 L) f) (k : ConcaveOn ℝ (Icc 0 L) g) :
    ConcaveOn ℝ (Icc 0 L) (fun t => min (f t) (g t)) := by
  refine ⟨h.1,?_⟩
  intro x hx y hy a b ha hb s
  exact le_min (le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)) (h.2 hx hy ha hb s))
    (le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)) (k.2 hx hy ha hb s))

end TropicalRR.After044
