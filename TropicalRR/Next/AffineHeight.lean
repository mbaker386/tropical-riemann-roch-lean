module
public import TropicalRR.Next.ChainEnds

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {M N : Model X} (C : CutData M N)

theorem constantChain {t : M.Height} {u : N.Height} (h : Generic M t)
    (a : ∀ e j, chainSlope C u e j = slope M t e) (D : Divisor X) (d : Supports M D) :
    Generic N u ∧ b M D t = b N D u := by
  have g : Generic N u := (genericChain C u).mpr fun e j => by rw [a]; exact h e
  have w : Supports M (b N D u) := by
    apply supportOld C (B := b N D u) (liftSupport _)
    intro e i
    rw [defectJoint C D g,supportIff.mp d _ (jointOff C e i),chainCeil,chainCeil,a,a,zero_add,sub_self]
  refine ⟨g,onVerts (liftSupport _) w ?_⟩
  intro v
  rw [defectAt,defectOld C D g,genericSum h]
  simp only [outerTerms,chainCeil,a,edgeEnds]

theorem affineSubdivision :
  ∀ {X : Type u} [MetricSpace X] (M N : Model X) (C : CutData M N) (D : Divisor X),
    Supports M D → ∀ t : M.Height, Generic M t → ∀ u : N.Height,
    restrictHeight (M := M) (N := N) C.keeps u = t →
    (∀ e, ∀ j : Fin (C.cuts e).n,
      let k := C.index ⟨e,j⟩
      slope N u k = if C.rev e j then -slope M t e else slope M t e) →
      Generic N u ∧ b M D t = b N D u := by
  intro X _ M N C D d t h u _ w
  refine constantChain C h ?_ D d
  intro e j
  have q : slope N u (indexOf C e j) = if backward C e j then -slope M t e else slope M t e :=
    w e (slot C e j)
  rw [fineSlope] at q
  split at q
  · exact neg_injective q
  exact q

end TropicalRR.Next
