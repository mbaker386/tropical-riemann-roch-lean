module
public import TropicalRR.Proofs.Geometry.Star
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {M N : Model X} {x : X} {r s t : ℝ}

/-- Abbreviation for the three verified small-star conclusions. -/
def Rays (M : Model X) (x : X) (r : ℝ) : Prop :=
  (∀ i : M.EndAt x, 2*r < (arm M i).len) ∧
  (∀ y, y ∈ Metric.ball x r ↔ ∃ i : M.EndAt x, ∃ s ∈ Ico 0 r, (arm M i).run s = y) ∧
  ∀ i j : M.EndAt x, ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 r,
    dist ((arm M i).run s) ((arm M j).run t) = if i = j then |s-t| else s+t

theorem rays (M : Model X) (hx : x ∈ M.verts) : ∃ r, 0 < r ∧ Rays M x r :=
  smallStar M ⟨x,hx⟩

theorem radial (h : Rays M x r) (i : M.EndAt x) (hs : s ∈ Icc 0 r) :
    dist ((arm M i).run s) x = s := by
  have k := h.2.2 i i s hs 0 ⟨le_rfl,hs.1.trans hs.2⟩
  rwa [ite_eq_left rfl,show (arm M i).run 0 = x from i.property,sub_zero,abs_of_nonneg hs.1] at k

theorem hitRay (h : Rays M x r) (hs : s < r) {y : X} (hy : dist y x = s) :
    ∃ i : M.EndAt x, (arm M i).run s = y := by
  obtain ⟨i,t,p,rfl⟩ := (h.2.1 y).mp (Metric.mem_ball.mpr (hy.trans_lt hs))
  rw [radial h i (Ico_subset_Icc_self p)] at hy
  exact ⟨i,by rw [← hy]⟩

theorem rayInj (h : Rays M x r) (a : 0 < s) (b : s ≤ r) :
    Function.Injective (fun i : M.EndAt x => (arm M i).run s) := by
  intro i j eq
  by_contra ne
  have k := h.2.2 i j s ⟨a.le,b⟩ s ⟨a.le,b⟩
  change (arm M i).run s = (arm M j).run s at eq
  rw [ite_eq_right ne,eq,dist_self] at k
  linarith

theorem raySign (h : Rays M x r) (i : M.EndAt x) (b : s ≤ r)
    {y : X} (a : dist y x ≤ s) (lt : s < r) :
    let q := s - dist ((arm M i).run s) y
    (q = dist y x ∧ (arm M i).run (dist y x) = y) ∨ q = -dist y x := by
  obtain ⟨j,e⟩ := hitRay h (a.trans_lt lt) (y := y) rfl
  have k := h.2.2 i j s ⟨dist_nonneg.trans a,b⟩ _ ⟨dist_nonneg,a.trans b⟩
  rw [e] at k
  dsimp only
  by_cases n : i = j
  · subst j
    rw [ite_eq_left rfl,abs_of_nonneg (sub_nonneg.mpr a)] at k
    exact .inl ⟨by linarith,e⟩
  rw [ite_eq_right n] at k
  exact .inr (by linarith)

theorem matchEnds :
  ∀ {X : Type u} [MetricSpace X] (M N : Model X) (x : X), x ∈ M.verts → x ∈ N.verts →
    ∃ σ : M.EndAt x ≃ N.EndAt x, ∀ i,
      SameGerm ((M.edge i.val.1).orient i.val.2)
        ((N.edge (σ i).val.1).orient (σ i).val.2) := by
  intro X _ M N x m n
  obtain ⟨r,hr,H⟩ := rays M m
  obtain ⟨s,hs,K⟩ := rays N n
  obtain ⟨a,p,b⟩ := exists_between (lt_min hr hs)
  obtain ⟨l,u⟩ := lt_min_iff.mp b
  choose f eq using fun i => hitRay K u (radial H i ⟨p.le,l.le⟩)
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      apply rayInj H p l.le
      exact (eq i).symm.trans (by rw [e];exact eq j)
    intro j
    obtain ⟨i,q⟩ := hitRay H l (radial K j ⟨p.le,u.le⟩)
    exact ⟨i,rayInj K p u.le ((eq i).trans q)⟩
  refine ⟨Equiv.ofBijective f bij,fun i => ⟨a,p,by change a ≤ (arm M i).len; linarith [H.1 i],
    by change a ≤ (arm N (f i)).len; linarith [K.1 (f i)],?_⟩⟩
  intro t ht
  change (arm M i).run t = (arm N (f i)).run t
  rcases ht.1.eq_or_lt with e|e
  · subst t
    exact i.property.trans (f i).property.symm
  have ht' : t ∈ Icc 0 r := ⟨ht.1,ht.2.trans l.le⟩
  have k := H.2.2 i i a ⟨p.le,l.le⟩ t ht'
  rw [ite_eq_left rfl,abs_of_nonneg (sub_nonneg.mpr ht.2)] at k
  have q := raySign K (f i) u.le ((radial H i ht').trans_le ht.2) u
  dsimp only at q
  rw [eq,radial H i ht',k] at q
  rcases q with ⟨_,d⟩|d
  · exact d.symm
  linarith

end TropicalRR.Next
