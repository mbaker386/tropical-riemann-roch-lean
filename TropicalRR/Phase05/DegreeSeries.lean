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

variable [MetricSpace X] {D : Divisor X} {M : Submodule T (X → T)}

theorem degreeCriterion :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
    ∀ (D : Divisor X) (M : Submodule T (X → T)), (↑M : Set (X → T)) ⊆ H0 D → M ≠ ⊥ →
    ∃ (k : ℕ) (E : Divisor X), 0 < k ∧ bnPlusOne D M = (k : ℕ∞) ∧
      subTest D E M ∧ degree E = (k : ℤ) ∧ (∀ F, subTest D F M → (k : ℤ) ≤ degree F) ∧
      ∀ j : ℕ, ((j : ℕ∞) < bnPlusOne D M ↔
        ∀ F, Effective F → degree F = (j : ℤ) →
          ∃ f : RationalFunction X, FiniteSection D f ∧ tropicalize f.val ∈ M ∧ F ≤ D + principal f) := by
  intro X _ g D M sub n
  let S := {j : ℕ | ∃ F, subTest D F M ∧ degree F = (j:ℤ)}
  obtain ⟨B,b,r⟩ := testAttained g D
  have sn : S.Nonempty := by
    refine ⟨tau D,B,⟨b.1.1,?_⟩,r⟩
    rintro ⟨f,_,_,h⟩
    exact b.1.2 ⟨f,by rwa [FiniteSection,Effective,sub_add_eq_add_sub,sub_nonneg]⟩
  let k := sInf S
  obtain ⟨E,t,d⟩ := show k ∈ S from Nat.sInf_mem sn
  have lower (F) (w : subTest D F M) : (k:ℤ) ≤ degree F := by
    have m := degreeNonneg w.1
    have q : k ≤ (degree F).toNat :=
      Nat.sInf_le (s := S) (show _ ∈ S from ⟨F,w,by omega⟩)
    omega
  have e : bnPlusOne D M = k := by
    refine le_antisymm (subBound t d) (le_sInf ?_)
    rintro a ⟨F,i,w,z,rfl⟩
    exact_mod_cast (show k ≤ i from Nat.sInf_le (s := S) (show i ∈ S from ⟨F,w,z⟩))
  have pos : 0 < k := by
    by_contra! z
    obtain ⟨f,v,m⟩ := subWitness sub n
    exact t.2 ⟨f,v,m,by rw [zeroDegree t.1 (by omega)]; exact v⟩
  refine ⟨k,E,pos,e,t,d,lower,fun j => ?_⟩
  rw [e,Nat.cast_lt]
  constructor
  · intro h F u a
    by_contra y
    have := lower _ ⟨u,y⟩
    omega
  intro h
  by_contra! y
  obtain ⟨q⟩ := graphPoint g
  let p : Fin (j-k) → X := fun _ => q
  have a : E ≤ E + tupleDiv p := le_add_of_nonneg_right (tupleEffective p)
  obtain ⟨f,v,m,w⟩ := h _ (le_trans t.1 a) (by rw [degreeAdd,d,tupleDegree,Fintype.card_fin]; omega)
  exact t.2 ⟨f,v,m,a.trans w⟩

theorem compactSeries (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D) (n : M ≠ ⊥)
    (cp : ∃ q, IsCompact (normalized D M q)) :
    bnPlusOne D M = evaluationDimension (M : Set (X → T)) := by
  refine le_antisymm (sampleLowerBound g D M sub).2 ?_
  obtain ⟨k,E,pos,e,t,d,lo,_⟩ := degreeCriterion g D M sub n
  obtain ⟨p,w⟩ := simpleSub g sub cp t d
  let _ : Nonempty (Fin k) := ⟨⟨0,pos⟩⟩
  obtain ⟨a,h⟩ := selectionForSubmodule g D M sub cp p (fun _ => 1) (fun _ => zero_lt_one)
    (by rw [onesRequest]; exact w)
  obtain ⟨f,_,m⟩ := subWitness sub n
  obtain ⟨u,hu,_⟩ := compactNormal g sub (sampleNonzero p a m) cp
  rw [e]
  exact sampleBound (selectedSample g sub pos p a lo h hu)

end TropicalRR.After026
