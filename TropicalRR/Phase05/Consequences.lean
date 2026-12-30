module
public import TropicalRR.Phase05.Series
public import TropicalRR.Phase05.Persistence
public import TropicalRR.Phase05.Deletion

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

theorem rankConsequences :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
    ∀ (D : Divisor X) (M : Submodule T (X → T)), (M : Set (X → T)) ⊆ H0 D → M ≠ ⊥ →
      (M.FG → (independenceRank M = bnPlusOne D M ↔
        evaluationDimension (M : Set (X → T)) = independenceRank M)) ∧
      ∀ r : ℕ, (∀ E, Effective E → degree E = (r : ℤ) → ¬ subTest D E M) →
        (∀ f : Fin (r+2) → X → ℝ, (∀ i, tropicalize (f i) ∈ M) → ¬ independent f) →
        evaluationDimension (M : Set (X → T)) = (r : ℕ∞) + 1 := by
  intro X _ g D M sub n
  obtain ⟨low,high,eq,closed⟩ := series g D M sub n
  constructor
  · intro fg
    rw [eq (closed fg),eq_comm]
  intro r pass dep
  apply le_antisymm
  · apply high.trans
    apply sSup_le
    rintro _ ⟨k,f,m,w,rfl⟩
    rw [← Nat.cast_add_one,Nat.cast_le]
    by_contra! u
    let e : Fin (r+2) ↪ Fin k := Fin.castLEEmb (by omega)
    exact persistence g e f (by omega) (fun i => sectionCont g sub (m i))
      (dep (f ∘ e) (fun i => m (e i))) w
  obtain ⟨k,_,_,a,_,_,_,crit⟩ := degreeCriterion g D M sub n
  have h : (r : ℕ∞) < bnPlusOne D M := by
    apply (crit r).mpr
    intro E v d
    by_contra z
    exact pass E v d ⟨v,z⟩
  apply le_trans _ low
  rw [a,Nat.cast_lt] at h
  rw [a,← Nat.cast_add_one,Nat.cast_le]
  exact h

end TropicalRR.After026
