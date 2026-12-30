module
public import TropicalRR.Phase06.Duality
public import TropicalRR.Phase05.Dimension
public import TropicalRR.Next.PositiveTest

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {M : Model X} {D : Divisor X}

theorem negativeDegrees (g : IsMetricGraph X) (d : Supports M D) :
    (∀ t : M.Height, Generic M t →
      (tau (canonical g - D) : ℤ) ≤ degree (negativePart (b M D t))) ∧
    ∃ t : M.Height, Generic M t ∧
      degree (negativePart (b M D t)) = (tau (canonical g - D) : ℤ) := by
  obtain ⟨u,h,e⟩ := heightMinimum (supportSub (canonicalSupported g M) d)
  have flip (t : M.Height) (p : Generic M t) :
      degree (negativePart (b M D t)) = degree (positivePart (b M (canonical g-D) (-t))) := by
    rw [(Next.complement g M D d t p).2.2]
    rfl
  refine ⟨fun t p => ?_,-u,genericNeg h.1,?_⟩
  · rw [flip t p,← e]
    exact h.2 _ (genericNeg p)
  rw [flip _ (genericNeg h.1),neg_neg,e]

theorem indexFormula :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (M : Model X) (D : Divisor X),
    Supports M D →
    ∃ p q : ℕ, h0 D = (p : ℕ∞) ∧ h1 D = (q : ℕ∞) ∧
      (p : ℤ) - (q : ℤ) = degree D + 1 - genus g ∧
      (∃ t : M.Height, Generic M t ∧ degree (positivePart (b M D t)) = (p : ℤ) ∧
        degree (negativePart (b M D t)) = (q : ℤ)) ∧
      (∀ t, Generic M t → (p : ℤ) ≤ degree (positivePart (b M D t)) ∧
        (q : ℤ) ≤ degree (negativePart (b M D t))) ∧
      (∀ t, IsMinimum M (fun s => degree (positivePart (b M D s))) t ↔
        IsMinimum M (fun s => degree (negativePart (b M D s))) t) := by
  intro X _ g M D d
  obtain ⟨t,h,p⟩ := heightMinimum d
  obtain ⟨low,u,gu,q⟩ := negativeDegrees g d
  have k := (compareMinima g M D d t).mp h
  have n : degree (negativePart (b M D t)) = (tau (canonical g-D) : ℤ) :=
    le_antisymm ((k.2 u gu).trans_eq q) (low t h.1)
  have dif := (partsDegree _).trans (Next.complement g M D d t h.1).1
  rw [p,n] at dif
  refine ⟨tau D,tau (canonical g-D),(evaluationDimension_eq_rank_add_one g D).1,
    (serreDuality g D).1.trans (evaluationDimension_eq_rank_add_one g _).1,
    dif,⟨t,h.1,p,n⟩,?_,compareMinima g M D d⟩
  exact fun s a => ⟨p.symm.trans_le (h.2 s a),low s a⟩

end TropicalRR.After036
