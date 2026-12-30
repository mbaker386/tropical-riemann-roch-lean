module
public import TropicalRR.Phase06.ArmMetric
public import TropicalRR.Phase06.StarSums

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {D : Divisor X}

theorem realizeStar (g : IsMetricGraph X) (S : Star D) :
    ∃ M : Model X, S.Realized M := by
  obtain ⟨M,s,d,v,h⟩ := replacementModel S g
  obtain ⟨f,p⟩ := germIndex v S.directions
  refine ⟨M,s,d,v,f,fun i => ?_⟩
  obtain ⟨j,e⟩ := h i
  let k : M.EndAt S.center := ⟨(j,false),show (M.edge j).src = S.center by
    rw [e,(S.directions.1 i).2]⟩
  have q : Geo.arm M k = S.arm i := e
  have t : k = f i := germEnd v (by rw [q]; exact p i)
  change (S.arm i).Agrees (Geo.arm M (f i))
  rw [← t,q]
  exact ⟨rfl,fun _ _ => rfl⟩

theorem starCoverage :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    (∀ S : Star D, ∃ M : Model X, S.Realized M) ∧
    (∀ M : Model X, M.Simple → Supports M D → ∀ x ∈ M.verts,
      ∃ S : Star D, S.center = x ∧ S.Realized M) ∧
    (∀ a b, starPair D a b ↔ ∃ (M : Model X) (S : Star D) (n : Fin S.n → ℤ),
      S.Realized M ∧ (∑ i, n i) = D S.center + 1 ∧
      a = generator S.center + endpointTerm S n ∧ b = endpointTerm S n) ∧
    (∀ S : Star D, ∀ n, (∑ i, n i) ≤ D S.center + 1 →
      rawPoint D S.center + projection (starCon D) (endpointTerm S n) =
        projection (starCon D) (endpointTerm S n)) := by
  intro X _ g D
  refine ⟨realizeStar g,starFromModel g D,?_,smallerSum g D⟩
  intro a b
  constructor
  · rintro ⟨S,n,e,p,q⟩
    obtain ⟨M,h⟩ := realizeStar g S
    exact ⟨M,S,n,h,e,p,q⟩
  rintro ⟨_,S,n,_,e,p,q⟩
  exact ⟨S,n,e,p,q⟩

end TropicalRR.After036
