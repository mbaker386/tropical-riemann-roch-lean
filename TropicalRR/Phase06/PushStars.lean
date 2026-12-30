module
public import TropicalRR.Phase06.PointDual
public import TropicalRR.Next.Transport

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable {Y : Type v} [MetricSpace X] [MetricSpace Y] (φ : X ≃ᵢ Y)

theorem moveSegment {c : Chart X} (s : Segment c) : Segment (c.push φ) := by
  refine ⟨fun _ u _ v h => s.1 u v (φ.injective h),
    φ.continuous.comp_continuousOn s.2.1,?_⟩
  intro a ha b hb h
  change eVariationOn (φ ∘ c.run) (Icc a b) = _
  rw [← s.2.2 _ ha _ hb h]
  simp only [eVariationOn,Function.comp_apply,φ.edist_eq]

theorem recoverGerm {a b : Chart X} (h : SameGerm (a.push φ) (b.push φ)) :
    SameGerm a b := by
  obtain ⟨r,p,u,v,e⟩ := h
  exact ⟨r,p,u,v,fun t ht => φ.injective (e _ ht)⟩

theorem recoverBranch {x : X} (h : Branch (φ x)) : Branch x := by
  obtain ⟨a,u,k⟩ := h
  refine ⟨fun i => (a i).push φ.symm,fun i => ⟨moveSegment _ (u i).1,?_⟩,
    fun i j e => k i j (recoverGerm φ.symm e)⟩
  exact (congrArg φ.symm (u i).2).trans (φ.symm_apply_apply x)

theorem moveDirections {x : X} {n : ℕ} {a : Fin n → Chart X} (h : Directions x a) :
    Directions (φ x) (fun i => (a i).push φ) := by
  refine ⟨fun i => ⟨moveSegment _ (h.1 i).1,congrArg φ (h.1 i).2⟩,
    fun i j e => h.2.1 i j (recoverGerm φ e),?_⟩
  intro c s q
  obtain ⟨i,r,p,u,v,e⟩ := h.2.2 _ (moveSegment φ.symm s)
    ((congrArg φ.symm q).trans (φ.symm_apply_apply _))
  refine ⟨i,r,p,u,v,fun t ht => ?_⟩
  exact (φ.apply_symm_apply _).symm.trans (congrArg φ (e t ht))

variable {D : Divisor X} {E : Divisor Y}

def moveStar (w : ∀ x, E (φ x) = D x) (S : Star D) : Star E where
  center := φ S.center
  n := S.n
  pos := S.pos
  arm i := (S.arm i).push φ
  directions := moveDirections φ S.directions
  meet := by
    rintro i j n _ ⟨⟨s,hs,rfl⟩,t,ht,e⟩
    have k := S.meet i j n (show (S.arm i).run s ∈ _ from
      ⟨⟨s,hs,rfl⟩,t,ht,φ.injective e⟩)
    exact congrArg φ (mem_singleton_iff.mp k)
  clear := by
    rintro i _ ⟨s,hs,rfl⟩
    obtain ⟨a,b⟩ := S.clear i _ ⟨s,hs,rfl⟩
    exact ⟨fun p => a (recoverBranch φ p),(w _).trans b⟩

theorem moveRaw (w : ∀ x, E (φ x) = D x) :
    ∃ F : Q D →ₗ[T] Q E, ∀ x, F (rawPoint D x) = rawPoint E (φ x) := by
  let f := fun x => rawPoint E (φ x)
  apply rawLift D f
  rintro _ _ ⟨S,n,h,rfl,rfl⟩
  let U := moveStar φ w S
  have r : ∑ i, n i = E U.center + 1 := by
    change _ = E (φ S.center) + 1
    rw [w,h]
  have b : extend f (endpointTerm S n) = projection (starCon E) (endpointTerm U n) := by
    simp only [endpointTerm,map_sum,map_smul,genValue]
    rfl
  rw [map_add,genValue,b]
  exact boundaryRelation U n r

end TropicalRR.After036
