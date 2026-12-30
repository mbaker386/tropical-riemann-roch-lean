module
public import TropicalRR.Next.PositiveTest

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {M : Model X} {D : Divisor X} {t : M.Height}

theorem minTestAt (d : Supports M D)
    (h : IsMinimum M (fun s => degree (positivePart (b M D s))) t) :
    MinTest D (positivePart (b M D t)) := by
  obtain ⟨a,x,g,w⟩ := positiveTest M D d
  exact ⟨a t h.1,fun E z => (h.2 x g).trans (w.2 E z)⟩

theorem negativeTest (g : IsMetricGraph X) (d : Supports M D)
    (h : IsMinimum M (fun s => degree (negativePart (b M D s))) t) :
    MinTest (canonical g - D) (negativePart (b M D t)) := by
  have a := supportSub (canonicalSupported g M) d
  have flip (s : M.Height) (w : Generic M s) :
      positivePart (b M (canonical g-D) (-s)) = negativePart (b M D s) := by
    rw [(complement g M D d s w).2.2]
    rfl
  rw [← flip t h.1]
  apply minTestAt a
  refine ⟨genericNeg h.1,fun s w => ?_⟩
  have k := flip (-s) (genericNeg w)
  rw [neg_neg] at k
  dsimp only
  rw [k,flip t h.1]
  exact h.2 _ (genericNeg w)

theorem simultaneousOnSubdivision :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (M N : Model X),
    Refines N M → ∀ D : Divisor X, Supports N D →
      ∃ t : N.Height, Generic N t ∧ Supports M (b N D t) ∧
        IsMinimum N (fun s => degree (positivePart (b N D s))) t ∧
        IsMinimum N (fun s => degree (negativePart (b N D s))) t ∧
        MinTest D (positivePart (b N D t)) ∧
        MinTest (canonical g - D) (negativePart (b N D t)) := by
  intro X _ g M N h D d
  obtain ⟨x,a,_⟩ := heightMinimum d
  obtain ⟨t,k,s,l,_⟩ := moveDefectToVertices M N h D d x a.1
  have p : IsMinimum N (fun y => degree (positivePart (b N D y))) t :=
    ⟨k,fun y j => l.trans (a.2 y j)⟩
  have q := (compareMinima g N D d t).mp p
  exact ⟨t,k,s,p,q,minTestAt d p,negativeTest g d q⟩

theorem doubleAttainment :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (M : Model X) (D : Divisor X),
    ∃ E F, MinTest D E ∧ MinTest (canonical g - D) F ∧
      Supports M E ∧ Supports M F ∧ Disjoint (supp E) (supp F) := by
  intro X _ g M D
  obtain ⟨N,_,h,_,d,_⟩ := supportingRefinement M D 0 0
  obtain ⟨t,_,s,_,_,p,q⟩ := simultaneousOnSubdivision g M N h D d
  exact ⟨_,_,p,q,supportPos s,supportNeg s,(divisorLaws (b N D t)).2.2.2.1⟩

theorem vertices_rankDetermining :
  ∀ {X : Type u} [MetricSpace X] (M : Model X), RankDetermining (M.verts : Set X) := by
  intro X _ M D
  obtain ⟨E,_,e,_,s,_⟩ := doubleAttainment ⟨M⟩ M D
  exact ⟨E,e,s⟩

end TropicalRR.Next
