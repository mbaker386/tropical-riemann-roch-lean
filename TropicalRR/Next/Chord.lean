module
public import TropicalRR.Next.Principal
public import TropicalRR.Proofs.Interval.Corner
public import TropicalRR.Proofs.Interval.Concavity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open TropicalRR.Interval

theorem tiltMin {L : ℝ} {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 L))
    (good : ∀ t ∈ Ioo 0 L, ∃ k, InteriorCoeff L f t k ∧ 0 ≤ k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ L) (_ab : a < b)
    (m : ℝ) (same : f a - m*a = f b - m*b) :
    ∀ t ∈ Icc a b, f a - m*a ≤ f t - m*t := by
  let F (x : ℝ) := f x - m*x
  have ct : ContinuousOn F (Icc a b) :=
    (h.mono (Icc_subset_Icc ha hb)).sub (continuousOn_const.mul continuousOn_id)
  intro t ht
  by_contra! bad
  obtain ⟨z,hz,mn⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht⟩ ct
  have closed : IsClosed {y ∈ Icc a b | F y = F z} :=
    isClosed_Icc.isClosed_eq ct continuousOn_const
  obtain ⟨x,⟨hx,e⟩,first⟩ := (isCompact_Icc.of_isClosed_subset closed
    (fun _ h => h.1)).exists_isLeast ⟨z,hz,rfl⟩
  have l : F x < F a := e.trans_lt ((mn ht).trans_lt bad)
  have r : F x < F b := l.trans_eq same
  have ax := hx.1.lt_of_ne (fun q => l.ne (congrArg F q.symm))
  have xb := hx.2.lt_of_ne (fun q => r.ne (congrArg F q))
  obtain ⟨k,⟨i,j,⟨u,p,_,_,A⟩,⟨v,q,_,_,B⟩,rfl⟩,non⟩ :=
    good x ⟨ha.trans_lt ax,xb.trans_le hb⟩
  let d := min (min u v) (min (x-a) (b-x))
  have pos : 0 < d := lt_min (lt_min p q) (lt_min (sub_pos.mpr ax) (sub_pos.mpr xb))
  obtain ⟨w,s⟩ := le_min_iff.mp (le_refl d)
  obtain ⟨du,dv⟩ := le_min_iff.mp w
  obtain ⟨dl,dr⟩ := le_min_iff.mp s
  have left : x-d ∈ Icc a b := ⟨by linarith,by linarith⟩
  have right : x+d ∈ Icc a b := ⟨by linarith,by linarith⟩
  have lower : F x < F (x-d) := by
    refine (e.trans_le (mn left)).lt_of_ne (fun w => ?_)
    exact (sub_lt_self x pos).not_ge (first ⟨left,w.symm.trans e⟩)
  have upper := e.trans_le (mn right)
  dsimp only [F] at lower upper
  rw [A d ⟨pos.le,du⟩] at lower
  rw [B d ⟨pos.le,dv⟩] at upper
  have sum : (i : ℝ)+j ≤ 0 := by exact_mod_cast neg_nonneg.mp non
  linarith only [lower,upper,mul_nonpos_of_nonpos_of_nonneg sum pos.le]

theorem coeffConcave {L : ℝ} {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 L))
    (good : ∀ t ∈ Ioo 0 L, ∃ k, InteriorCoeff L f t k ∧ 0 ≤ k) :
    ConcaveOn ℝ (Icc 0 L) f := by
  apply LinearOrder.concaveOn_of_lt (convex_Icc _ _)
  intro x hx y hy xy a b ha hb ab
  let m := (f y-f x)/(y-x)
  have k : m * (y-x) = f y-f x := div_mul_cancel₀ _ (sub_pos.mpr xy).ne'
  have E : f x - m*x = f y - m*y := by linarith
  have mem := convex_Icc (𝕜 := ℝ) x y (left_mem_Icc.mpr xy.le)
    (right_mem_Icc.mpr xy.le) ha.le hb.le ab
  simp only [smul_eq_mul] at mem ⊢
  have u := tiltMin h good hx.1 hy.2 xy m E _ mem
  have e : a*f x + b*f y - m*(a*x+b*y) = f x - m*x := by
    linear_combination (f x - m*x)*ab - b*E
  linarith

theorem offSupport {D : Divisor X} {S : Set X} (h : Disjoint S (supp D))
    {x : X} (hx : x ∈ S) : D x = 0 :=
  by_contra fun n => Set.disjoint_left.mp h hx (Finsupp.mem_support_iff.mpr n)

theorem onOpenEdge :
  ∀ {X : Type u} [MetricSpace X] (D : Divisor X) (M : Model X) (e : M.Edge),
    Disjoint (M.edge e).openArc (supp D) → ∀ f : RationalFunction X,
    (∀ x ∈ (M.edge e).openArc, RegularAt D f x) ↔
      ConcaveOn ℝ (M.edge e).dom (f.val ∘ (M.edge e).run) := by
  intro X _ D M e h f
  constructor
  · intro H
    apply coeffConcave ((ratContinuous f).comp_continuousOn (chartLip M e).continuousOn)
    intro t ht
    refine ⟨_,insideCoeff M f e t ht,?_⟩
    have g := H _ ⟨_,ht,rfl⟩
    rwa [RegularAt,Finsupp.add_apply,offSupport h ⟨_,ht,rfl⟩,zero_add] at g
  intro conc y hy
  obtain ⟨t,ht,rfl⟩ := hy
  rw [RegularAt,Finsupp.add_apply,offSupport h ⟨_,ht,rfl⟩,zero_add]
  obtain ⟨k,w,v⟩ := I01.interiorNonneg (g := f.val ∘ (M.edge e).run)
    ⟨rfl,rfl,onEdge M f e,conc⟩ ht
  obtain ⟨l,r,a,b,c⟩ := insideCoeff M f e t ht
  rwa [c,← (I01.coefficient_iff a b k).mp w]

end TropicalRR.Next
