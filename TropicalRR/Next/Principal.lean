module
public import TropicalRR.Next.Coefficients

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable {c d : Chart X} {f : X → ℝ} {l k : ℤ}

theorem outgoingRestrict (e : SameGerm c d) (h : HasOutgoing f c l) : HasOutgoing f d l := by
  obtain ⟨a,p,_,u,g⟩ := e
  obtain ⟨b,q,_,w⟩ := h
  refine ⟨min a b,lt_min p q,(min_le_left _ _).trans u,?_⟩
  intro t ht
  have z : c.src = d.src := g _ (left_mem_Icc.mpr p.le)
  rw [← g _ ⟨ht.1,ht.2.trans (min_le_left _ _)⟩,← z]
  exact w _ ⟨ht.1,ht.2.trans (min_le_right _ _)⟩

theorem outgoingGermEq (e : SameGerm c d) (h : HasOutgoing f c l) (a : HasOutgoing f d k) :
    l = k := by
  obtain ⟨_,p,_,u⟩ := outgoingRestrict e h
  obtain ⟨_,q,_,v⟩ := a
  exact I01.germUnique (g := f ∘ d.run) p q u v

theorem outUnique (h : HasOutgoing f c l) (a : HasOutgoing f c k) : l = k :=
  outgoingGermEq (germRefl c) h a

variable [MetricSpace X] {M : Model X} {m : M.Edge → ℤ}

theorem outgoingAffine (h : AffineOnModel M f m) (x : X) (i : M.EndAt x) :
    HasOutgoing f (arm M i) (outOn M m x i) :=
  ⟨_,(arm M i).pos,le_rfl,(linearOrient _ _ _ _).mpr (h i.val.1)⟩

theorem affineAt (f : RationalFunction X) (x : X) :
    ∃ N : Model X, x ∈ N.verts ∧ ∃ n, AffineOnModel N f.val n := by
  obtain ⟨A,m,h⟩ := f.property
  obtain ⟨N,v,C,_⟩ := cut A {x}
  obtain ⟨k,w,_⟩ := refineAffine C h
  exact ⟨N,by simp [v],k,w⟩

theorem outExists (f : RationalFunction X) (c : Chart X) (h : Segment c) :
    ∃ m, HasOutgoing f.val c m := by
  obtain ⟨M,mv,m,H⟩ := affineAt f c.src
  obtain ⟨i,g⟩ := germFind mv c h rfl
  exact ⟨_,outgoingRestrict (germSymm g) (outgoingAffine H _ i)⟩

theorem individualSlopes :
  ∀ {X : Type u} [MetricSpace X] (f : RationalFunction X) (c : Chart X), Segment c →
    (∃! m, HasOutgoing f.val c m) ∧
    ∀ d, Segment d → SameGerm c d → ∀ m, HasOutgoing f.val c m ↔ HasOutgoing f.val d m := by
  intro X _ f c h
  obtain ⟨k,a⟩ := outExists f c h
  exact ⟨⟨k,a,fun _ b => outUnique b a⟩,fun d _ e _ =>
    ⟨outgoingRestrict e,outgoingRestrict (germSymm e)⟩⟩

theorem principalDirs (f : RationalFunction X) (x : X) {n : ℕ} {c : Fin n → Chart X}
    (h : Directions x c) :
    ∃ m : Fin n → ℤ, (∀ i, HasOutgoing f.val (c i) (m i)) ∧ principal f x = -(∑ i, m i) := by
  obtain ⟨M,mv,m,H⟩ := affineAt f x
  obtain ⟨σ,g⟩ := germIndex mv h
  refine ⟨outOn M m x ∘ σ,fun i => outgoingRestrict (germSymm (g i))
      (outgoingAffine H _ _),?_⟩
  rw [principalEq f H,divAt]
  exact congrArg Neg.neg (Equiv.sum_comp σ (outOn M m x)).symm

theorem principalDegree (f : RationalFunction X) : degree (principal f) = 0 := by
  obtain ⟨M,m,H⟩ := f.property
  rw [principalEq f H,divDegree]

theorem principalComputation :
  ∀ {X : Type u} [MetricSpace X] (f : RationalFunction X),
    Continuous f.val ∧ (∀ D, HasDivisor f.val D ↔ D = principal f) ∧
    degree (principal f) = 0 ∧
    (∀ M : Model X, ∀ m, AffineOnModel M f.val m →
      principal f = divOn M m ∧ Supports M (principal f) ∧
      (∀ x ∈ M.verts, principal f x = -(∑ i : M.EndAt x, outOn M m x i)) ∧
      (∀ N : Model X, Refines N M → ∃ m', AffineOnModel N f.val m' ∧ divOn N m' = divOn M m)) ∧
    (∀ x n (c : Fin n → Chart X), Directions x c →
      ∃ m : Fin n → ℤ, (∀ i, HasOutgoing f.val (c i) (m i)) ∧ principal f x = -(∑ i, m i)) ∧
    (∀ M : Model X, ∀ e, ∀ x ∈ (M.edge e).interior,
      Interval.InteriorCoeff (M.edge e).len (f.val ∘ (M.edge e).run) x
        (principal f ((M.edge e).run x))) := by
  intro X _ f
  refine ⟨ratContinuous f,?_,principalDegree f,?_,fun x _ _ h => principalDirs f x h,
    fun M e => insideCoeff M f e⟩
  · intro D
    constructor
    · rintro ⟨M,m,h,rfl⟩
      exact (principalEq f h).symm
    rintro rfl
    obtain ⟨M,m,h⟩ := f.property
    exact ⟨M,m,h,(principalEq f h).symm⟩
  intro M m h
  rw [principalEq f h]
  refine ⟨rfl,divSupport M m,fun x _ => divAt M m x,?_⟩
  intro N n
  obtain ⟨C,_⟩ := cutDataOfSubset M N n
  exact refineAffine C h

end TropicalRR.Next
