module
public import TropicalRR.Phase06.Vanishing

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {M : Model X} {D : Divisor X}

theorem nuIdentity (d : Supports M D) (t : M.Height) :
    liftVertices M (nu M t) = D - b M D t := by
  apply onVerts (liftSupport _) (supportSub d (liftSupport _))
  intro x
  change liftVertices M (nu M t) x.val = (D - b M D t) x.val
  rw [liftValue,Finsupp.sub_apply,defectAt,nu]
  omega

theorem nullNu (M : Model X) (t : M.Height) :
    b M (liftVertices M (nu M t)) t = 0 := by
  apply onVerts (liftSupport _) (supportIff.mpr (fun _ _ => rfl))
  intro x
  change b M (liftVertices M (nu M t)) t x.val = (0 : ℤ)
  rw [defectAt,liftValue,nu]
  omega

theorem acyclicCompletion :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (M : Model X),
    (∀ t, Generic M t →
      (∀ D : Divisor X, Supports M D → liftVertices M (nu M t) = D - b M D t) ∧
      degree (liftVertices M (nu M t)) = genus g - 1 ∧
      EmptySystem (liftVertices M (nu M t)) ∧
      EmptySystem (canonical g - liftVertices M (nu M t))) ∧
    (∀ D : Divisor X, Supports M D → EmptySystem D →
      ∃ t, Generic M t ∧ D ≤ liftVertices M (nu M t)) ∧
    (∀ D : Divisor X, Supports M D → EmptySystem D → degree D = genus g - 1 →
      ∃ t, Generic M t ∧ D = liftVertices M (nu M t)) := by
  intro X _ g M
  refine ⟨?_,?_,?_⟩
  · intro t gen
    let A := liftVertices M (nu M t)
    have a : Supports M A := liftSupport _
    have z : b M A t = 0 := nullNu M t
    obtain ⟨l,r,h⟩ := Next.complement g M A a t gen
    rw [z,show degree (0 : Divisor X) = 0 from map_zero Finsupp.degree] at l
    rw [z,neg_zero] at h
    refine ⟨fun _ d => nuIdentity d t,by change degree A = _; omega,?_,?_⟩
    · exact (empty_iff_exists_generic_nonpositive M A a).mpr ⟨t,gen,z.le⟩
    exact (empty_iff_exists_generic_nonpositive M _ (supportSub (canonicalSupported g M) a)).mpr
      ⟨-t,r,h.le⟩
  · intro D d n
    obtain ⟨t,p,w⟩ := (empty_iff_exists_generic_nonpositive M D d).mp n
    exact ⟨t,p,by rw [nuIdentity d t,sub_eq_add_neg]; exact le_add_of_nonneg_right (neg_nonneg.mpr w)⟩
  intro D d n q
  obtain ⟨t,p,w⟩ := zeroDefect g d n q
  exact ⟨t,p,by rw [nuIdentity d t,w,sub_zero]⟩

end TropicalRR.After036
