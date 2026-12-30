module
public import TropicalRR.Next.Rays
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {x : X} {d : Chart X} {M : Model X} {r : ℝ}

theorem flipSegment (h : Segment d) : Segment d.flip := by
  let f (s : ℝ) := d.len - s
  have ct : Continuous f := continuous_const.sub continuous_id
  have dec : Antitone f := fun _ _ ab => sub_le_sub_left ab _
  refine ⟨fun s hs t ht e => ?_,h.2.1.comp ct.continuousOn
    (fun _ hs => flipDom d hs),?_⟩
  · exact sub_right_inj.mp (h.1 (flipDom d hs) (flipDom d ht) e)
  intro a ha b hb ab
  have eq : f '' Icc a b = Icc (f b) (f a) :=
    Subset.antisymm (fun _ ⟨_,ht,he⟩ => he ▸ ⟨dec ht.2,dec ht.1⟩)
      (intermediate_value_Icc' ab ct.continuousOn)
  change eVariationOn (d.run ∘ f) _ = _
  rw [eVariationOn.comp_eq_of_antitoneOn d.run f (dec.antitoneOn _),eq,
    h.2.2 _ (flipDom d hb) _ (flipDom d ha) (dec ab)]
  simp

theorem armSegment (i : M.EndAt x) : Segment (arm M i) := by
  unfold arm
  cases i.val.2
  · exact edgeSegment _ _
  exact flipSegment (edgeSegment _ _)

theorem radialBound (h : Segment d) (z : d.src = x) {t : ℝ} (ht : t ∈ d.dom) :
    dist (d.run t) x ≤ t := by
  have v := eVariationOn.edist_le d.run (right_mem_Icc.mpr ht.1) (left_mem_Icc.mpr ht.1)
  rw [h.2.2 _ (zeroDom _) _ ht ht.1,sub_zero,edist_dist,show d.run 0 = x from z] at v
  exact (ENNReal.ofReal_le_ofReal_iff ht.1).mp v

theorem radiusParam (h : Segment d) (z : d.src = x) (H : Rays M x r) (i : M.EndAt x)
    {a : ℝ} (ha : a ≤ d.len) (ar : a < r)
    (same : ∀ t ∈ Icc 0 a, (arm M i).run (dist (d.run t) x) = d.run t) :
    ∀ t ∈ Icc 0 a, dist (d.run t) x = t := by
  let p (t : ℝ) := dist (d.run t) x
  have sub : Icc 0 a ⊆ d.dom := Icc_subset_Icc le_rfl ha
  have ct : ContinuousOn p (Icc 0 a) := (LipschitzWith.dist_left x).continuous.comp_continuousOn (h.2.1.mono sub)
  have zero : p 0 = 0 := by simp only [p,show d.run 0 = x from z,dist_self]
  have inj : InjOn p (Icc 0 a) := by
    intro s hs t ht e
    exact h.1 (sub hs) (sub ht) ((same s hs).symm.trans ((congrArg (arm M i).run e).trans (same t ht)))
  have inc : MonotoneOn p (Icc 0 a) := by
    intro s hs t ht st
    by_contra! bad
    obtain ⟨b,hb,e⟩ := intermediate_value_Icc hs.1 (ct.mono (Icc_subset_Icc le_rfl hs.2))
      (show p t ∈ Icc (p 0) (p s) from ⟨zero.trans_le dist_nonneg,bad.le⟩)
    have eq := inj ⟨hb.1,hb.2.trans hs.2⟩ ht e
    exact bad.ne (congrArg p (le_antisymm (eq ▸ hb.2) st))
  intro t ht
  have pt : p t ≤ t := radialBound h z (sub ht)
  refine le_antisymm pt ((ENNReal.ofReal_le_ofReal_iff (show 0 ≤ p t from dist_nonneg)).mp ?_)
  have sub' : Icc 0 t ⊆ Icc 0 a := Icc_subset_Icc le_rfl ht.2
  have eq : EqOn ((arm M i).run ∘ p) d.run (Icc 0 t) := fun y hy => same y (sub' hy)
  have k : p '' Icc 0 t ⊆ Icc 0 (p t) := by
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨dist_nonneg,inc (sub' hb) ht hb.2⟩
  have lip : LipschitzOnWith 1 (arm M i).run (Icc 0 (p t)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro b hb c hc
    have w : Icc 0 (p t) ⊆ Icc 0 r := Icc_subset_Icc le_rfl (pt.trans (ht.2.trans ar.le))
    simp [H.2.2 i i b (w hb) c (w hc),Real.dist_eq]
  have v := h.2.2 _ (zeroDom _) _ (sub ht) ht.1
  have bound := varUpper _ lip
  rw [sub_zero] at v bound
  rw [← v,← eVariationOn.congr eq,eVariationOn.comp_eq_of_monotoneOn _ p (inc.mono sub')]
  exact (eVariationOn.mono _ k).trans bound

theorem onRay (h : Segment d) (z : d.src = x) (H : Rays M x r) (hr : 0 < r) :
    ∃ i : M.EndAt x, SameGerm d (arm M i) := by
  obtain ⟨a,p,b⟩ := exists_between (lt_min d.pos hr)
  obtain ⟨ha,ar⟩ := lt_min_iff.mp b
  have sub : Icc 0 a ⊆ d.dom := Icc_subset_Icc le_rfl ha.le
  have A : a ∈ Icc 0 a := right_mem_Icc.mpr p.le
  have B (t) (ht : t ∈ Icc 0 a) := (radialBound h z (sub ht)).trans ht.2
  obtain ⟨i,hi⟩ := hitRay H ((B _ A).trans_lt ar) (y := d.run a) rfl
  let q (t : ℝ) := a - dist ((arm M i).run a) (d.run t)
  have ct : ContinuousOn q (Icc 0 a) :=
    continuousOn_const.sub ((LipschitzWith.dist_right _).continuous.comp_continuousOn (h.2.1.mono sub))
  have nz (t) (ht : t ∈ Icc 0 a) (pos : 0 < t) : 0 < dist (d.run t) x :=
    dist_pos.mpr (fun e => pos.ne (h.1 (zeroDom _) (sub ht) (z.trans e.symm)))
  have qa : 0 < q a := by
    have k := H.2.2 i i a (Ico_subset_Icc_self ⟨p.le,ar⟩) _ ⟨dist_nonneg,(B _ A).trans ar.le⟩
    rw [hi,ite_eq_left rfl,abs_of_nonneg (sub_nonneg.mpr (B _ A))] at k
    unfold q
    linarith [nz a A p]
  have same : ∀ t ∈ Icc 0 a, (arm M i).run (dist (d.run t) x) = d.run t := by
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · subst t
      rw [show d.run 0 = x from z,dist_self]
      exact i.property
    rcases raySign H i ar.le (B t ht) ar with ⟨_,v⟩|neg
    · exact v
    obtain ⟨s,hs,w⟩ := intermediate_value_Icc ht.2 (ct.mono (Icc_subset_Icc ht.1 le_rfl))
      (show (0:ℝ) ∈ Icc (q t) (q a) from ⟨neg.trans_le (neg_nonpos.mpr dist_nonneg),qa.le⟩)
    have hsa : s ∈ Icc 0 a := ⟨ht.1.trans hs.1,hs.2⟩
    have u := nz s hsa (e.trans_le hs.1)
    unfold q at w
    rcases raySign H i ar.le (B s hsa) ar with ⟨d',_⟩|d' <;> linarith
  refine ⟨i,a,p,ha.le,by linarith [H.1 i],fun t ht => ?_⟩
  have k := same t ht
  rwa [radiusParam h z H i ha.le ar same t ht,eq_comm] at k

end TropicalRR.Next
