module
public import TropicalRR.Phase06.PartnerRealization
public import TropicalRR.Next.Vertices
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

theorem prescribedOnVertices :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (M : Model X) (D E : Divisor X),
    MinTest D E → Supports M E →
      ∃ F, MinTest (canonical g - D) F ∧ Supports M F ∧ Disjoint (supp E) (supp F) ∧
        degree (D - E + F) = genus g - 1 ∧ EmptySystem (D - E + F) ∧
        ∀ N : Model X, Refines N M → Supports N D →
          ∃ t : N.Height, Generic N t ∧
            positivePart (b N D t) = E ∧ negativePart (b N D t) = F := by
  intro X _ g M D E m e
  obtain ⟨F,h,u,n,c,z,w⟩ :=
    complementaryTestDivisors g D E _ m (vertices_rankDetermining M)
  exact ⟨F,h,u,n,c,z,fun N r d => w N d (fun _ a => r (e a)) (fun _ a => r (u a))⟩

theorem symmetricPartners :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D F : Divisor X) (A : Set X),
    MinTest (canonical g - D) F → RankDetermining A →
    ∃ E, MinTest D E ∧ supp E ⊆ A ∧ Disjoint (supp E) (supp F) ∧
      degree (D - E + F) = genus g - 1 ∧ EmptySystem (D - E + F) ∧
      ∀ M : Model X, Supports M D → Supports M E → Supports M F →
        ∃ t, Generic M t ∧ positivePart (b M D t) = E ∧ negativePart (b M D t) = F := by
  intro X _ g D F A m a
  obtain ⟨E,s,best,minE,_,v,h,n⟩ := choosePartner g (canonical g - D) F A m a
  have right : MinTest D E := by rwa [sub_sub_cancel] at minE
  have w := partnerDegrees g _ _ _ m best
  have eq : canonical g - (canonical g - D - F + E) = D - E + F := by abel
  have k : EmptySystem (D-E+F) := eq ▸ w.2.2.2.2.1
  have d : degree (D-E+F) = genus g - 1 := by
    have c := (modelInvariants g g.some g.some).2.2.2.2.1
    rw [← eq,degreeSub,v,c]
    omega
  refine ⟨E,right,s,n.symm,d,k,?_⟩
  intro M sd se sf
  obtain ⟨t,p,_,l,r⟩ := realizePartner g _ _ _ m.1.1 right.1.1 n v h M
    (supportSub (canonicalSupported g M) sd) sf se
  have q := (Next.complement g M D sd (-t) (genericNeg p)).2.2
  rw [neg_neg] at q
  rw [q] at l r
  refine ⟨-t,genericNeg p,?_,l⟩
  rwa [negativePart,neg_neg] at r

end TropicalRR.After036
