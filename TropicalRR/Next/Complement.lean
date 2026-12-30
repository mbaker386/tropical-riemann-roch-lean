module
public import TropicalRR.Next.Defect

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

theorem ceilPair {a : ℝ} (h : ∀ m : ℤ, a ≠ m) : ⌈a⌉ + ⌈-a⌉ = 1 := by
  rw [Int.ceil_neg,(Int.ceil_eq_floor_add_one_iff_notMem _).mpr (by
    rintro ⟨m,w⟩
    exact h m w.symm)]
  omega

theorem nonintNeg {a : ℝ} (h : ∀ m : ℤ, a ≠ m) : ∀ m : ℤ, -a ≠ m := by
  intro m e
  apply h (-m)
  rw [Int.cast_neg,← e,neg_neg]

variable [MetricSpace X] {M : Model X} {t : M.Height}

theorem slopeNeg (t : M.Height) (e : M.Edge) : slope M (-t) e = -slope M t e := by
  simp only [slope,Pi.neg_apply,← neg_div,neg_sub,neg_sub_neg]

theorem genericNeg (h : Generic M t) : Generic M (-t) := by
  intro e
  rw [slopeNeg]
  exact nonintNeg (h e)

theorem ceilingTotal (h : Generic M t) : ∑ x, ceilingSum M t x = (M.size : ℤ) := by
  unfold ceilingSum
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : M.Edge, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      exact ceilPair (h e)
    _ = _ := by simp [Model.Edge]

theorem ceilingBoth (h : Generic M t) (x : M.Vertex) :
    ceilingSum M t x + ceilingSum M (-t) x = (M.valence x.val : ℤ) := by
  rw [Model.valence,ite_eq_left x.property,endCount,ceilingSum,ceilingSum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have c := ceilPair (h e)
  simp only [slopeNeg,neg_neg,Subtype.ext_iff,Model.start,Model.finish]
  split_ifs <;> omega

theorem canonicalAt (g : IsMetricGraph X) (M : Model X) (x : X) :
    canonical g x = (M.valence x : ℤ) - 2 := by
  rw [canonical,canonEq _ M,canonCoeff]

theorem canonicalSupported (g : IsMetricGraph X) (M : Model X) : Supports M (canonical g) := by
  rw [canonical,canonEq _ M]
  exact canonSupport M

theorem complement :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (M : Model X)
    (D : Divisor X), Supports M D → ∀ t, Generic M t →
      degree (b M D t) = degree D + 1 - genus g ∧
      Generic M (-t) ∧ b M (canonical g - D) (-t) = -b M D t := by
  intro X _ g M D d t h
  refine ⟨?_,genericNeg h,?_⟩
  · rw [vertexSum (M := M) (D := b M D t) (liftSupport _),vertexSum d,genus,genusEq _ M,genusOn]
    simp only [defectAt,Finset.sum_sub_distrib,Finset.sum_add_distrib,ceilingTotal h,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    rw [show Fintype.card M.Vertex = M.verts.card from Fintype.card_coe _]
    omega
  ext y
  rw [Finsupp.neg_apply]
  by_cases v : y ∈ M.verts
  · let x : M.Vertex := ⟨y,v⟩
    change b M _ (-t) x.val = -b M _ t x.val
    rw [defectAt,defectAt,Finsupp.sub_apply,canonicalAt g M]
    have q := ceilingBoth h x
    omega
  rw [defectOff _ _ v,defectOff _ _ v,neg_zero]

omit [MetricSpace X] in
theorem partsDegree (D : Divisor X) :
    degree (positivePart D) - degree (negativePart D) = degree D := by
  rw [← degreeSub,← (divisorLaws D).2.2.1]

theorem compareParts (g : IsMetricGraph X) (D : Divisor X) (d : Supports M D)
    {s : M.Height} (h : Generic M t) (k : Generic M s) :
    degree (positivePart (b M D t)) ≤ degree (positivePart (b M D s)) ↔
    degree (negativePart (b M D t)) ≤ degree (negativePart (b M D s)) := by
  have a := (partsDegree _).trans (complement g M D d t h).1
  have u := (partsDegree _).trans (complement g M D d s k).1
  omega

theorem compareMinima :
  ∀ {X : Type u} [MetricSpace X] (_g : IsMetricGraph X) (M : Model X) (D : Divisor X),
    Supports M D →
    ∀ t, IsMinimum M (fun s => degree (positivePart (b M D s))) t ↔
        IsMinimum M (fun s => degree (negativePart (b M D s))) t := by
  intro X _ g M D d t
  exact ⟨fun ⟨h,w⟩ => ⟨h,fun s k => (compareParts g D d h k).mp (w s k)⟩,
    fun ⟨h,w⟩ => ⟨h,fun s k => (compareParts g D d h k).mpr (w s k)⟩⟩

end TropicalRR.Next
