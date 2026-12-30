module
public import TropicalRR.Phase05.Movement

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {D : Divisor X} {M : Submodule T (X → T)} {k : ℕ}

theorem sampleTest (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (h : SampleSize (M : Set (X → T)) k) : ∃ p : Fin k ↪ X, subTest D (tupleDiv p) M := by
  obtain ⟨pos,s,m,n,_,w⟩ := h
  rcases sub m with z|⟨u,_,rfl⟩
  · exact (n z).elim
  let _ : Nonempty (Fin k) := ⟨⟨0,pos⟩⟩
  obtain ⟨p,a,H⟩ := w (D+principal u).support
  refine ⟨p,tupleEffective p,?_⟩
  rintro ⟨f,hf,b,l⟩
  obtain ⟨i,r⟩ := (tupleMinimum g sub m p).mp H f.val b
  have v := l (p i)
  rw [tupleAt,missChip u hf (a i) r] at v
  omega

theorem subBound {E : Divisor X} (t : subTest D E M) (h : degree E = k) :
    bnPlusOne D M ≤ k := sInf_le ⟨E,k,t,h,rfl⟩

theorem sampleLowerBound :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
    ∀ (D : Divisor X) (M : Submodule T (X → T)), (↑M : Set (X → T)) ⊆ H0 D →
    (∀ k, SampleSize (M : Set (X → T)) k → ∃ p : Fin k ↪ X,
      subTest D (∑ i, point (p i)) M) ∧
    bnPlusOne D M ≤ evaluationDimension (M : Set (X → T)) := by
  intro X _ g D M sub
  refine ⟨fun _ h => sampleTest g sub h,?_⟩
  unfold evaluationDimension
  split
  · rename_i z
    have t : subTest D 0 M := by
      refine ⟨le_rfl,?_⟩
      rintro ⟨f,_,a,_⟩
      exact tropNe g _ (z _ a)
    exact subBound (k := 0) t (by simp [degree])
  apply le_sInf
  rintro d ⟨k,h,rfl⟩
  obtain ⟨p,t⟩ := sampleTest g sub h
  exact subBound t (by rw [tupleDegree,Fintype.card_fin])

end TropicalRR.After026
