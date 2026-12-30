module
public import TropicalRR.Phase05.Contact
public import TropicalRR.Phase05.Samples

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {D : Divisor X}

theorem sampleAtTau (g : IsMetricGraph X) (n : ¬ EmptySystem D) :
    SampleSize (H0 D) (tau D) := by
  obtain ⟨p,h⟩ := simpleAtTau g D
  have pos : 0 < tau D := by
    by_contra! z
    have e := h.1.2
    rw [zeroDegree h.1.1 (by rw [tupleDegree,Fintype.card_fin]; omega),sub_zero] at e
    exact n e
  let _ : Nonempty (Fin (tau D)) := ⟨⟨0,pos⟩⟩
  obtain ⟨a,w⟩ := selectionDirect g D p (fun _ => 1) (fun _ => zero_lt_one)
    (by rw [onesRequest]; exact h.1)
  obtain ⟨R,c,_⟩ := sectionModule g D
  obtain ⟨v,hv⟩ := not_not.mp n
  have m : tropicalize v.val ∈ R := c.symm.subset (.inr ⟨v,hv,rfl⟩)
  obtain ⟨u,hu,_⟩ := (normalForm g D n R c).1 _ (sampleNonzero p a m)
  have lo (E : Divisor X) (s : subTest D E R) : (tau D:ℤ) ≤ degree E := by
    have k := h.2 _ ((fullTest c).mp s)
    rwa [tupleDegree,Fintype.card_fin] at k
  rw [← c]
  apply selectedSample g c.subset pos p a lo _ hu
  intro f b _ i l
  exact w f b i l

theorem tauMinimum (g : IsMetricGraph X) {k : ℕ} (s : SampleSize (H0 D) k) : tau D ≤ k := by
  obtain ⟨R,c,_⟩ := sectionModule g D
  rw [← c] at s
  obtain ⟨p,hp⟩ := (sampleLowerBound g D R c.subset).1 k s
  obtain ⟨_,hm,e⟩ := testAttained g D
  have w := hm.2 _ ((fullTest c).mp hp)
  change _ ≤ degree (tupleDiv p) at w
  rw [e,tupleDegree,Fintype.card_fin] at w
  exact_mod_cast w

theorem emptyDimension (d : EmptySystem D) : h0 D = 0 := by
  apply (zeroDimension _).mpr
  rintro s (e|⟨f,h,_⟩)
  · exact e
  exact (d ⟨f,h⟩).elim

theorem evaluationDimension_eq_rank_add_one :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    h0 D = (tau D : ℕ∞) ∧
    (∃ E, MinTest D E ∧ degree E = rank D + 1 ∧ degree E = (tau D : ℤ)) ∧
    (EmptySystem D → h0 D = 0) ∧ (¬EmptySystem D → SampleSize (H0 D) (tau D)) := by
  intro X _ g D
  obtain ⟨E,h,d⟩ := testAttained g D
  refine ⟨?_,⟨E,h,by rw [d,rank,sub_add_cancel],d⟩,emptyDimension,sampleAtTau g⟩
  by_cases e : EmptySystem D
  · have b := (testAndRank g D).2.2.1.mpr e
    unfold rank at b
    rw [emptyDimension e,show tau D = 0 by omega,Nat.cast_zero]
  obtain ⟨f,hf⟩ := not_not.mp e
  have m : tropicalize f.val ∈ H0 D := .inr ⟨f,hf,rfl⟩
  exact ((sampleAttainment (H0 D) ⟨_,m,tropNe g _⟩).2 _).mpr
    ⟨sampleAtTau g e,fun _ => tauMinimum g⟩

end TropicalRR.After026
