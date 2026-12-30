module
public import TropicalRR.Proofs.Geometry.Edge
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Order.Interval.Set.Image
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable [MetricSpace X]

/-- Traverse a single chart move on any positive time interval. -/
theorem drawMove (M : Model X) (e : M.Edge) {s t a b : ℝ}
    (hs : s ∈ (M.edge e).dom) (ht : t ∈ (M.edge e).dom) (ab : a < b) :
    ∃ p : ℝ → X, ContinuousOn p (Icc a b) ∧ p a = (M.edge e).run s ∧ p b = (M.edge e).run t ∧
      eVariationOn p (Icc a b) = ENNReal.ofReal |t-s| := by
  let u (x : ℝ) := s + (t-s)*((x-a)/(b-a))
  have ha : u a = s := by simp [u]
  have hb : u b = t := by simp [u,div_self (sub_ne_zero.mpr ab.ne')]
  have ct : Continuous u :=
    continuous_const.add (continuous_const.mul ((continuous_id'.sub continuous_const).div_const _))
  have inc {x y : ℝ} (h : x ≤ y) : (x-a)/(b-a) ≤ (y-a)/(b-a) :=
    div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (sub_nonneg.mpr ab.le)
  have cont := (chartLip M e).continuousOn
  have len := (edgeSegment M e).2.2
  refine ⟨(M.edge e).run ∘ u,?_,by simp [ha],by simp [hb],?_⟩
  · apply cont.comp ct.continuousOn
    intro x hx
    rcases le_total s t with h|h
    · have m : Monotone u := fun _ _ w => add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (inc w) (sub_nonneg.mpr h))
      have i := m.image_Icc_subset (a := a) (b := b)
      rw [ha,hb] at i
      exact (i.trans (Icc_subset_Icc hs.1 ht.2)) ⟨x,hx,rfl⟩
    have m : Antitone u := fun _ _ w => add_le_add le_rfl
      (mul_le_mul_of_nonpos_left (inc w) (sub_nonpos.mpr h))
    have i := m.image_Icc_subset (a := a) (b := b)
    rw [ha,hb] at i
    exact (i.trans (Icc_subset_Icc ht.1 hs.2)) ⟨x,hx,rfl⟩
  rcases le_total s t with h|h
  · have m : Monotone u := fun _ _ w => add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (inc w) (sub_nonneg.mpr h))
    have i := Set.Subset.antisymm m.image_Icc_subset (intermediate_value_Icc ab.le ct.continuousOn)
    rw [eVariationOn.comp_eq_of_monotoneOn _ u (m.monotoneOn _),i,ha,hb,
      len _ hs _ ht h,abs_of_nonneg (sub_nonneg.mpr h)]
  have m : Antitone u := fun _ _ w => add_le_add le_rfl
    (mul_le_mul_of_nonpos_left (inc w) (sub_nonpos.mpr h))
  have i := Set.Subset.antisymm m.image_Icc_subset (intermediate_value_Icc' ab.le ct.continuousOn)
  rw [eVariationOn.comp_eq_of_antitoneOn _ u (m.antitoneOn _),i,hb,ha,
    len _ ht _ hs h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]

theorem drawChain (M : Model X) {x y : X} {l : ℝ} (h : M.Chain x y l)
    {a b : ℝ} (ab : a < b) :
    ∃ p : ℝ → X, ContinuousOn p (Icc a b) ∧ p a = x ∧ p b = y ∧
      eVariationOn p (Icc a b) = ENNReal.ofReal l := by
  induction h generalizing a b with
  | nil =>
    exact ⟨fun _ => x,continuousOn_const,rfl,rfl,by
      rw [ENNReal.ofReal_zero,eVariationOn.eq_zero_iff]; intros; exact edist_self _⟩
  | step e hs ht prev ih =>
    obtain ⟨m,am,mb⟩ := exists_between ab
    obtain ⟨p,c,l,r,v⟩ := ih am
    obtain ⟨q,d,l',r',w⟩ := drawMove M e hs ht mb
    let f (s : ℝ) := if s ≤ m then p s else q s
    have left : EqOn f p (Icc a m) := fun _ hx => ite_eq_left hx.2
    have right : EqOn f q (Icc m b) := by
      intro s h
      rcases h.1.eq_or_lt with he|he
      · subst s; simpa [f] using r.trans l'.symm
      exact ite_eq_right he.not_ge
    refine ⟨f,?_,(left (left_mem_Icc.mpr am.le)).trans l,
      (right (right_mem_Icc.mpr mb.le)).trans r',?_⟩
    · rw [← Icc_union_Icc_eq_Icc am.le mb.le]
      exact (c.congr left).union_of_isClosed (d.congr right) isClosed_Icc isClosed_Icc
    rw [← varSplit _ am.le mb.le,eVariationOn.congr left,eVariationOn.congr right,v,w,
      ENNReal.ofReal_add (chainNonneg prev) (abs_nonneg _)]

end Geo
open Geo

theorem intrinsicDistance :
  ∀ {X : Type u} [MetricSpace X] (_ : IsMetricGraph X) (x y : X),
    IsGLB {l : ENNReal | ∃ p : ℝ → X, ContinuousOn p (Icc 0 1) ∧ p 0 = x ∧
      p 1 = y ∧ eVariationOn p (Icc 0 1) = l} (edist x y) := by
  rintro X _ ⟨M⟩ x y
  constructor
  · rintro l ⟨p,_,rfl,rfl,rfl⟩
    exact eVariationOn.edist_le p (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro l hl
  have bound (a) (ha : a ∈ M.costs x y) : l ≤ ENNReal.ofReal a := by
    obtain ⟨p,c,h,k,v⟩ := drawChain M ha (show (0:ℝ) < 1 by exact zero_lt_one)
    exact hl ⟨p,c,h,k,v⟩
  obtain ⟨a,ha⟩ := (M.pathMetric x y).1
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bound a ha)
  rw [edist_dist,ENNReal.le_ofReal_iff_toReal_le fin dist_nonneg]
  apply (M.pathMetric x y).2.2
  intro b hb
  exact (ENNReal.le_ofReal_iff_toReal_le fin (chainNonneg hb)).mp (bound b hb)

end TropicalRR
