module
public import TropicalRR.Phase05.Order

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

theorem sampleBound {S : Set (X → T)} {k : ℕ} (h : SampleSize S k) :
    evaluationDimension S ≤ k := by
  unfold evaluationDimension
  split
  · exact bot_le
  exact sInf_le ⟨k,h,rfl⟩

theorem sampleAttainment :
  ∀ {X : Type u} (S : Set (X → T)), (∃ s ∈ S, s ≠ 0) →
    (evaluationDimension S = ⊤ ↔ ¬ ∃ k, SampleSize S k) ∧
    (∀ k : ℕ, evaluationDimension S = (k : ℕ∞) ↔
      SampleSize S k ∧ ∀ j, SampleSize S j → k ≤ j) := by
  rintro X S ⟨s,hs,n⟩
  unfold evaluationDimension
  split
  · rename_i h
    exact (n (h s hs)).elim
  let B := {d : ℕ∞ | ∃ k : ℕ, SampleSize S k ∧ d = k}
  have upper (k : ℕ) (h : SampleSize S k) : sInf B ≤ k := sInf_le ⟨k,h,rfl⟩
  have full : sInf B = ⊤ ↔ ¬ ∃ k, SampleSize S k := by
    constructor
    · rintro e ⟨k,h⟩
      apply ENat.natCast_ne_top k
      exact top_unique (e ▸ upper k h)
    intro h
    apply top_unique
    apply le_sInf
    rintro d ⟨k,q,_⟩
    exact (h ⟨k,q⟩).elim
  refine ⟨full,fun k => ?_⟩
  have low (j : ℕ) (l : ∀ i, SampleSize S i → j ≤ i) : (j : ℕ∞) ≤ sInf B := by
    apply le_sInf
    rintro d ⟨i,q,rfl⟩
    exact_mod_cast l i q
  change sInf B = _ ↔ _
  constructor
  · intro e
    have l (j : ℕ) (h : SampleSize S j) : k ≤ j := by
      have w := upper j h
      rw [e] at w
      exact_mod_cast w
    have u : {i | SampleSize S i}.Nonempty := by
      by_contra b
      exact ENat.natCast_ne_top k (e.symm.trans (full.mpr b))
    let t := sInf {i | SampleSize S i}
    have ht : SampleSize S t := Nat.sInf_mem u
    have q := low t (fun _ h => Nat.sInf_le (s := {i | SampleSize S i}) h)
    rw [e] at q
    have w : t = k := le_antisymm (by exact_mod_cast q) (l t ht)
    exact ⟨w ▸ ht,l⟩
  exact fun h => le_antisymm (upper _ h.1) (low _ h.2)

theorem zeroDimension :
  ∀ {X : Type u} (S : Set (X → T)), evaluationDimension S = 0 ↔ ∀ f ∈ S, f = 0 := by
  intro X S
  constructor
  · intro e s hs
    by_contra h
    have z := ((sampleAttainment S ⟨s,hs,h⟩).2 0).mp e
    exact (lt_irrefl 0) z.1.1
  intro h
  unfold evaluationDimension
  split
  · rfl
  · contradiction

theorem carrySamples {M : Type v} [AddCommMonoid M] [Module T M]
    {N : Type w} [AddCommMonoid N] [Module T N] (ι : M →ₗ[T] (X → T))
    (κ : N →ₗ[T] (X → T)) (φ : M ≃ₗ[T] N) (e : IsEvaluation κ)
    (c : X → ℝ) (h : ∀ m x, κ (φ m) x = scalar (c x) * ι m x)
    {k : ℕ} (s : SampleSize (range ι) k) : SampleSize (range κ) k := by
  obtain ⟨hk,_,⟨u,rfl⟩,n,_,w⟩ := s
  have a : φ u ≠ 0 := fun z => n (by rw [show u = 0 from φ.injective (by rw [z,map_zero]),map_zero])
  have b : κ (φ u) ≠ 0 := fun z => a (e.1 (by rw [z,map_zero]))
  refine ⟨hk,_,⟨φ u,rfl⟩,b,e.2 _ a,fun A => ?_⟩
  obtain ⟨p,q,r⟩ := w A
  refine ⟨p,q,?_⟩
  rintro _ ⟨y,rfl⟩ l x
  obtain ⟨v,rfl⟩ := φ.surjective y
  simp only [h,multOrder] at l ⊢
  exact r _ ⟨v,rfl⟩ l x

theorem evaluationInvariant :
  ∀ {X : Type u} {M : Type v} [AddCommMonoid M] [Module T M]
    {N : Type w} [AddCommMonoid N] [Module T N] (ι : M →ₗ[T] (X → T))
    (κ : N →ₗ[T] (X → T)) (φ : M ≃ₗ[T] N),
    IsEvaluation ι → IsEvaluation κ → PreservesEvaluations ι κ φ →
      evaluationDimension (range ι) = evaluationDimension (range κ) := by
  rintro X M _ _ N _ _ ι κ φ a b ⟨c,h⟩
  have back (y : N) (x : X) : ι (φ.symm y) x = scalar (-c x) * κ y x := by
    obtain ⟨m,rfl⟩ := φ.surjective y
    rw [φ.symm_apply_apply,h,cancelScalar]
  have zero : (∀ f ∈ range ι, f = 0) ↔ (∀ f ∈ range κ, f = 0) := by
    constructor
    · rintro H _ ⟨y,rfl⟩
      obtain ⟨m,rfl⟩ := φ.surjective y
      funext x
      rw [h,H _ ⟨m,rfl⟩,Pi.zero_apply,mul_zero]
    rintro H _ ⟨m,rfl⟩
    funext x
    have w := back (φ m) x
    rwa [φ.symm_apply_apply,H _ ⟨φ m,rfl⟩,Pi.zero_apply,mul_zero] at w
  have sz (k : ℕ) : SampleSize (range ι) k ↔ SampleSize (range κ) k :=
    ⟨carrySamples ι κ φ b c h,carrySamples κ ι φ.symm a _ back⟩
  simp only [evaluationDimension,zero,sz]

end TropicalRR.After026
