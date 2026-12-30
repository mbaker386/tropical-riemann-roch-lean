module
public import TropicalRR.Phase07.Halves
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open After026 After036 Geo
variable [MetricSpace X]

theorem constantPairs (S : Star (0 : Divisor X)) :
    let h : S.region → T := fun _ => scalar 0
    (h,1) ∉ S.pairs ∧ (h,0) ∈ S.pairs ∧ h ∈ S.regular := by
  intro h
  refine ⟨?_,⟨_,_,zeroLocal S,by simp,rfl,by simp⟩,.inr ⟨_,_,zeroLocal S,by simp,rfl⟩⟩
  rintro ⟨f,m,p,_,e,r⟩
  have w := initialUnique S _ _ _ _ (zeroLocal S) p e
  subst m
  change (1 : T) = _ at r
  simp at r

theorem sumPair {S : Star (0 : Divisor X)} (f : X → ℝ) (m : Fin S.n → ℤ)
    (l : S.localData f m) (w : f S.center = 0) (d : (∑ i, m i) = 1) :
    (S.restrict (tropicalize f), (1:T)) ∈ S.pairs := by
  exact ⟨f,m,l,by simp [d],rfl,by simp [d,w,scalarZero]⟩

theorem midpointPairs :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ c : Chart X,
    Segment c → c.len = 2 → c.closedArc = univ →
    ∃ S : Star (0 : Divisor X), S.center = c.run 1 ∧ S.region = univ ∧
      ∃ f g : X → ℝ,
        (∀ t ∈ c.dom, f (c.run t) = max 0 (t-1) ∧ g (c.run t) = max 0 (1-t)) ∧
        let P := (S.restrict (tropicalize f), (1 : T))
        let Q := (S.restrict (tropicalize g), (1 : T))
        let h : S.region → T := fun _ => scalar 0
        P ∈ S.pairs ∧ Q ∈ S.pairs ∧ P+Q = (h,1) ∧
        (h,1) ∈ S.pairModule ∧ (h,1) ∉ S.pairs ∧
        (h,0) ∈ S.pairModule ∧ (h,0) ∈ S.pairs ∧ h ∈ S.regular := by
  intro Y _ g c h len v
  let s : c.interior := ⟨1,zero_lt_one,by rw [len]; norm_num⟩
  let S := halfStar g h v s
  let a : Fin S.n → ℤ := ![1,0]
  let b : Fin S.n → ℤ := ![0,1]
  obtain ⟨f,f0,p,F⟩ := pasteArms S a 0
  obtain ⟨k,k0,q,K⟩ := pasteArms S b 0
  have forms (t : ℝ) (ht : t ∈ c.dom) :
      f (c.run t) = max 0 (t-1) ∧ k (c.run t) = max 0 (1-t) := by
    rcases le_total 1 t with w|w
    · have mem : t-1 ∈ (S.arm (0:Fin 2)).dom := ⟨sub_nonneg.mpr w,sub_le_sub ht.2 le_rfl⟩
      have e : (S.arm (0:Fin 2)).run (t-1) = c.run t :=
        congrArg c.run (show 1 + (t-1) = t by ring)
      rw [← e,F _ _ mem,K _ _ mem,max_eq_right (sub_nonneg.mpr w),
        max_eq_left (sub_nonpos.mpr w)]
      change 0 + ((1:ℤ):ℝ) * _ = _ ∧ 0 + ((0:ℤ):ℝ) * _ = _
      simp
    have mem : 1-t ∈ (S.arm (1:Fin 2)).dom := ⟨sub_nonneg.mpr w,sub_le_self _ ht.1⟩
    have e : (S.arm (1:Fin 2)).run (1-t) = c.run t := congrArg c.run (sub_sub_cancel _ _)
    rw [← e,F _ _ mem,K _ _ mem,max_eq_left (sub_nonpos.mpr w),
      max_eq_right (sub_nonneg.mpr w)]
    change 0 + ((0:ℤ):ℝ) * _ = _ ∧ 0 + ((1:ℤ):ℝ) * _ = _
    simp
  refine ⟨S,rfl,bothHalves g h v s,f,k,forms,?_⟩
  intro P Q z
  have l : P ∈ S.pairs := sumPair _ _ p f0 (by change (∑ i : Fin 2, ![1,0] i : ℤ) = 1; simp [Fin.sum_univ_two])
  have r : Q ∈ S.pairs := sumPair _ _ q k0 (by change (∑ i : Fin 2, ![0,1] i : ℤ) = 1; simp [Fin.sum_univ_two])
  have eq : P+Q = (z,1) := by
    refine Prod.ext (funext fun x => ?_) (MinTropical.add_self 1)
    change scalar (f x.val) + scalar (k x.val) = scalar 0
    obtain ⟨t,ht,et⟩ := show x.val ∈ c.closedArc by rw [v]; trivial
    rw [← et,scalarSum,(forms t ht).1,(forms t ht).2]
    congr 1
    rcases le_total t 1 with d|d
    · rw [max_eq_left (sub_nonpos.mpr d),min_eq_left (le_max_left _ _)]
    rw [max_eq_left (sub_nonpos.mpr d),min_eq_right (le_max_left _ _)]
  obtain ⟨bad,good,reg⟩ := constantPairs S
  refine ⟨l,r,eq,?_,bad,Submodule.subset_span good,good,reg⟩
  rw [← eq]
  exact S.pairModule.add_mem (Submodule.subset_span l) (Submodule.subset_span r)

theorem principalPartFailure :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ c : Chart X,
    Segment c → c.len = 2 → c.closedArc = univ →
    ∃ S : Star (0 : Divisor X), S.center = c.run 1 ∧ S.region = univ ∧
      ∃ p q, p ∈ S.pairs ∧ q ∈ S.pairs ∧ p.2 = 1 ∧ q.2 = 1 ∧
        p + q ∈ S.pairModule ∧ p + q ∉ S.pairs ∧ (p + q).1 ∈ S.regular := by
  intro Y _ g c h len v
  obtain ⟨S,sc,sr,f,k,_,p,q,eq,span,bad,_,_,reg⟩ := midpointPairs g c h len v
  refine ⟨S,sc,sr,_,_,p,q,rfl,rfl,?_⟩
  rw [eq]
  exact ⟨span,bad,reg⟩

theorem midpointInstance :
  ∃ c : Chart (Icc (0:ℝ) 2), IsMetricGraph (Icc (0:ℝ) 2) ∧
    Segment c ∧ c.len = 2 ∧ c.closedArc = univ ∧ (∀ t ∈ c.dom, (c.run t).val = t) ∧
    ∃ S : Star (0 : Divisor (Icc (0:ℝ) 2)), S.center = c.run 1 ∧ S.region = univ ∧
      ∃ f g : (Icc (0:ℝ) 2) → ℝ,
        (∀ t ∈ c.dom, f (c.run t) = max 0 (t-1) ∧ g (c.run t) = max 0 (1-t)) ∧
        let P := (S.restrict (tropicalize f), (1 : T))
        let Q := (S.restrict (tropicalize g), (1 : T))
        let h : S.region → T := fun _ => scalar 0
        P ∈ S.pairs ∧ Q ∈ S.pairs ∧ P+Q = (h,1) ∧
        (h,1) ∈ S.pairModule ∧ (h,1) ∉ S.pairs ∧
        (h,0) ∈ S.pairModule ∧ (h,0) ∈ S.pairs ∧ h ∈ S.regular := by
  let c : Chart (Icc (0:ℝ) 2) := ⟨2,by norm_num,fun t =>
    if h : t ∈ Icc (0:ℝ) 2 then ⟨t,h⟩ else ⟨0,by norm_num⟩⟩
  have eq (t) (ht : t ∈ c.dom) : (c.run t).val = t := by
    change t ∈ Icc (0:ℝ) 2 at ht
    simp [c,ht]
  have inj : InjOn c.run c.dom := fun s hs t ht e =>
    (eq s hs).symm.trans ((congrArg Subtype.val e).trans (eq t ht))
  have cov : c.closedArc = univ :=
    eq_univ_of_forall (fun x => ⟨x.val,x.property,Subtype.ext (eq x.val x.property)⟩)
  have d (s) (hs : s ∈ c.dom) (t) (ht : t ∈ c.dom) :
      dist (c.run s) (c.run t) = |s-t| := by
    rw [Subtype.dist_eq,Real.dist_eq,eq s hs,eq t ht]
  obtain ⟨⟨_,path⟩,w⟩ := oneModel inj cov d
  change _ = oneEdge c _ _ at w
  subst_vars
  let M : Model (Icc (0:ℝ) 2) := ⟨oneEdge c inj cov,path⟩
  have h : Segment c := edgeSegment M ⟨0,M.nonempty⟩
  exact ⟨c,⟨M⟩,h,rfl,cov,eq,midpointPairs ⟨M⟩ c h rfl cov⟩

end TropicalRR.After044
