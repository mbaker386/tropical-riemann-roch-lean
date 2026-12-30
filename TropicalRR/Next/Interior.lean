module
public import TropicalRR.Next.Directions
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] (M : Model X) (e : M.Edge) {a r : ℝ}

def flank (a : ℝ) (b : Bool) (t : ℝ) := if b then a-t else a+t

theorem flankMem (l : r < a) (u : r < (M.edge e).len-a)
    (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 r) : flank a b s ∈ (M.edge e).dom := by
  unfold flank Chart.dom
  split <;> constructor <;> linarith [hs.1,hs.2]

theorem flankDist (l : r < a) (u : r < (M.edge e).len-a)
    (b : Bool) {s t : ℝ} (hs : s ∈ Icc 0 r) (ht : t ∈ Icc 0 r) :
    dist ((M.edge e).run (flank a b s)) ((M.edge e).run (flank a b t)) = |s-t| := by
  have k : |flank a b s - flank a b t| = |s-t| := by
    cases b <;> simp [flank,abs_sub_comm t s]
  rw [halfExact M e (flankMem M e l u b hs) (flankMem M e l u b ht) ?_,k]
  rw [k,abs_le]
  constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]

theorem flankCenter (l : r < a) (u : r < (M.edge e).len-a)
    (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 r) :
    dist ((M.edge e).run (flank a b s)) ((M.edge e).run a) = s := by
  have h := flankDist M e l u b hs (left_mem_Icc.mpr (hs.1.trans hs.2))
  simpa [flank,abs_of_nonneg hs.1] using h

/-- The peak test gives an inverse estimate even if the chart has a shortcut. -/
theorem sphereFlank (p : 0 < r) (l : r < a) (u : r < (M.edge e).len-a)
    (y : X) (hy : dist y ((M.edge e).run a) = r) :
    ∃ b : Bool, (M.edge e).run (flank a b r) = y := by
  let w := min a ((M.edge e).len - a)
  have lt : r < w := lt_min l u
  let g (s : ℝ) := max 0 (w - |s-a|)
  have left : g 0 = 0 := by
    simp only [g,zero_sub,abs_neg,abs_of_pos (p.trans l)]
    exact max_eq_left (sub_nonpos.mpr (min_le_left _ _))
  have right : g (M.edge e).len = 0 := by
    unfold g
    rw [abs_of_pos (p.trans u)]
    exact max_eq_left (sub_nonpos.mpr (min_le_right _ _))
  have lip : ∀ s ∈ (M.edge e).dom, ∀ t ∈ (M.edge e).dom, |g s - g t| ≤ |s-t| := by
    intro s _ t _
    apply maxBound (by simp [abs_nonneg])
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact absBound s t a
  obtain ⟨h,hl,out,he⟩ := modifyEdge M.toCells e (constEdge _ 0) g left right lip
  have ha : a ∈ (M.edge e).dom := ⟨(p.trans l).le,by linarith⟩
  have k := lowerTest M hl ((M.edge e).run a) y
  rw [dist_comm,hy,he a ha,show g a = w by simp [g,(p.trans lt).le]] at k
  have inside : y ∈ (M.edge e).openArc := by
    by_contra n
    rw [out y n] at k
    linarith
  obtain ⟨s,hs,rfl⟩ := inside
  have d : s ∈ (M.edge e).dom := Ioo_subset_Icc_self hs
  rw [he s d] at k
  have b : r ≤ |s-a| := hy.symm.trans_le (stepDist M e d ha)
  have c : |s-a| = r := by
    unfold g at k
    rcases max_choice 0 (w - |s-a|) with h|h <;> rw [h] at k <;> linarith
  rcases le_total s a with z|z
  · rw [abs_of_nonpos (sub_nonpos.mpr z)] at c
    exact ⟨true,congrArg _ (show a-r = s by linarith)⟩
  rw [abs_of_nonneg (sub_nonneg.mpr z)] at c
  exact ⟨false,congrArg _ (show a+r = s by linarith)⟩

theorem twoSides (N : Model X) (ha : a ∈ (M.edge e).interior)
    (n : (M.edge e).run a ∈ N.verts) :
    ∃ f : Bool ≃ N.EndAt ((M.edge e).run a), ∃ r : ℝ, 0 < r ∧ r < a ∧
      r < (M.edge e).len-a ∧ ∀ b t, t ∈ Icc 0 r →
        (arm N (f b)).run t = (M.edge e).run (flank a b t) := by
  obtain ⟨d,p,H⟩ := rays N n
  obtain ⟨r,hr,h⟩ := exists_between (lt_min p (lt_min ha.1 (sub_pos.mpr ha.2)))
  obtain ⟨hrd,h'⟩ := lt_min_iff.mp h
  obtain ⟨l,u⟩ := lt_min_iff.mp h'
  choose f eq using fun b => hitRay H hrd (flankCenter M e l u b (right_mem_Icc.mpr hr.le))
  have bij : Function.Bijective f := by
    constructor
    · intro b c E
      have k := M.inj e (flankMem M e l u b (right_mem_Icc.mpr hr.le))
        (flankMem M e l u c (right_mem_Icc.mpr hr.le))
        ((eq b).symm.trans (by rw [E]; exact eq c))
      cases b <;> cases c <;> simp [flank] at k ⊢ <;> linarith
    intro i
    obtain ⟨b,q⟩ := sphereFlank M e hr l u _ (radial H i ⟨hr.le,hrd.le⟩)
    exact ⟨b,rayInj H hr hrd.le ((eq b).trans q)⟩
  refine ⟨Equiv.ofBijective f bij,r,hr,l,u,?_⟩
  intro b t ht
  change (arm N (f b)).run t = _
  rcases ht.1.eq_or_lt with k|k
  · subst t
    rw [show (arm N (f b)).run 0 = (M.edge e).run a from (f b).property]
    simp [flank]
  have w := flankCenter M e l u b ht
  have q := raySign H (f b) hrd.le (w.trans_le ht.2) hrd
  dsimp only at q
  rw [eq b,w,flankDist M e l u b (right_mem_Icc.mpr hr.le) ht,
    abs_of_nonneg (sub_nonneg.mpr ht.2)] at q
  rcases q with ⟨_,c⟩|c
  · exact c
  linarith

theorem markValence (N : Model X) (x : X) (n : x ∈ N.verts) :
    M.valence x = Nat.card (N.EndAt x) := by
  unfold Model.valence
  split_ifs with h
  · obtain ⟨f,_⟩ := matchEnds M N x h n
    exact Nat.card_congr f
  obtain ⟨i,s,hs,rfl⟩ := M.cover x h
  obtain ⟨f,_⟩ := twoSides M i N hs n
  simpa using Nat.card_congr f

end TropicalRR.Next
