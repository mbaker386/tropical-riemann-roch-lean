module
public import TropicalRR.Phase06.Completion
public import TropicalRR.Next.PositiveTest

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

theorem nuMinima :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (M : Model X)
    (D : Divisor X), Supports M D →
    (∀ t, Generic M t → liftVertices M (nu M t) = D - b M D t) ∧
    (∀ A : Divisor X, (Supports M A ∧ degree A = genus g - 1 ∧ EmptySystem A) ↔
       ∃ t, Generic M t ∧ A = liftVertices M (nu M t)) ∧
    (∃ A, Supports M A ∧ degree A = genus g - 1 ∧ EmptySystem A ∧
       degree (positivePart (D - A)) = rank D + 1) ∧
    (∀ A, degree A = genus g - 1 → EmptySystem A →
       rank D + 1 ≤ degree (positivePart (D - A))) := by
  intro X _ g M D d
  obtain ⟨w,_,c⟩ := acyclicCompletion g M
  refine ⟨fun t _ => nuIdentity d t,?_,?_,?_⟩
  · intro A
    constructor
    · exact fun ⟨s,e,n⟩ => c A s n e
    rintro ⟨t,h,rfl⟩
    exact ⟨liftSupport _,(w t h).2.1,(w t h).2.2.1⟩
  · obtain ⟨t,h,p⟩ := heightMinimum d
    obtain ⟨_,a,u,_⟩ := w t h.1
    refine ⟨_,liftSupport _,a,u,?_⟩
    rw [nuIdentity d t,sub_sub_cancel,p,rank,sub_add_cancel]
  intro A e h
  obtain ⟨N,_,_,_,sd,sa,_⟩ := supportingRefinement M D A 0
  obtain ⟨t,r,q⟩ := (acyclicCompletion g N).2.2 A sa h e
  obtain ⟨u,k,p⟩ := heightMinimum sd
  rw [q,nuIdentity sd t,sub_sub_cancel,rank,sub_add_cancel,← p]
  exact k.2 t r

end TropicalRR.After036
