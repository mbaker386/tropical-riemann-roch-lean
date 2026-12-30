module
public import TropicalRR.Next.Systems
public import TropicalRR.Next.Models
public import TropicalRR.Proofs.Geometry.Push

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable {Y : Type v} [MetricSpace X] [MetricSpace Y] (φ : X ≃ᵢ Y)

/-- Retain the exact oriented charts from the construction of pushCells. -/
theorem pushOriented (M : Model X) :
    ∃ N : Model Y, φ '' (M.verts : Set X) = (N.verts : Set Y) ∧
      ∃ σ : M.Edge ≃ N.Edge, ∀ e, N.edge (σ e) = (M.edge e).push φ := by
  obtain ⟨C,v,σ,h⟩ := pushed φ M
  have eq : ∀ e, ((M.edge e).push φ).Agrees ((C.edge (σ e)).orient false) := by
    intro e
    rw [h]
    exact ⟨rfl,fun _ _ => rfl⟩
  have test : C.LipTest := by
    intro f
    rw [← pullLip φ σ (fun _ => false) eq f,← modelTest M,lipIff,lipIff]
    simp only [Function.comp_apply]
    constructor
    · intro L x y
      rw [← φ.dist_eq]
      exact L _ _
    intro L a b
    obtain ⟨x,rfl⟩ := φ.surjective a
    obtain ⟨y,rfl⟩ := φ.surjective b
    rw [φ.dist_eq]
    exact L _ _
  exact ⟨⟨C,(characterize (linked C)).mpr test⟩,v,σ,h⟩

theorem moved (D : Divisor X) (x : X) : transportDivisor φ D (φ x) = D x := by
  change D (φ.symm (φ x)) = D x
  rw [φ.symm_apply_apply]

theorem moveInvariants (g : IsMetricGraph X) : ∃ h : IsMetricGraph Y,
    genus g = genus h ∧ transportDivisor φ (canonical g) = canonical h := by
  let M := Classical.choice g
  obtain ⟨N,v,σ,w⟩ := pushOriented φ M
  let h : IsMetricGraph Y := ⟨N⟩
  refine ⟨h,?_,?_⟩
  · rw [genus,genus,genusEq (Classical.choice h) N]
    have a : M.size = N.size := by simpa [Model.Edge] using Fintype.card_congr σ
    have b : M.verts.image φ = N.verts := Finset.coe_injective (Finset.coe_image.trans v)
    change genusOn M = genusOn N
    rw [genusOn,genusOn,← b,Finset.card_image_of_injective _ φ.injective,a]
  change transportDivisor φ (canonicalOn M) = canonicalOn (Classical.choice h)
  rw [canonEq _ N]
  ext y
  obtain ⟨x,rfl⟩ := φ.surjective y
  rw [moved,canonCoeff,canonCoeff,Model.valence,Model.valence]
  have i : φ x ∈ N.verts ↔ x ∈ M.verts := by
    change φ x ∈ (N.verts : Set Y) ↔ _
    rw [← v,φ.injective.mem_set_image]
    rfl
  simp only [i]
  split
  · rw [endCount,endCount,← Equiv.sum_comp σ]
    apply congrArg (· - (2:ℤ))
    apply Finset.sum_congr rfl
    intro e _
    simp [w,Chart.src,Chart.dst,Chart.push]
    rfl
  rfl

theorem moveFunction (f : RationalFunction X) : ∃ k : RationalFunction Y,
    k.val = f.val ∘ φ.symm ∧ principal k = transportDivisor φ (principal f) := by
  obtain ⟨M,m,H⟩ := f.property
  obtain ⟨N,_,σ,w⟩ := pushOriented φ M
  have A : AffineOnModel N (f.val ∘ φ.symm) (m ∘ σ.symm) := by
    intro j
    obtain ⟨e,rfl⟩ := σ.surjective j
    simp only [w,Chart.src,Chart.push,Function.comp_apply,φ.symm_apply_apply,σ.symm_apply_apply]
    exact H e
  let k : RationalFunction Y := ⟨_,N,_,A⟩
  refine ⟨k,rfl,?_⟩
  rw [principalEq f H,principalEq k A]
  ext y
  obtain ⟨x,rfl⟩ := φ.surjective y
  rw [moved,divOn,divOn,← Equiv.sum_comp σ,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro e _
  simp [contribution,w,Chart.src,Chart.dst,Chart.push,Finsupp.single_apply]

theorem moveSection (D : Divisor X) (s : X → T) (h : s ∈ H0 D) :
    s ∘ φ.symm ∈ H0 (transportDivisor φ D) := by
  rcases h with rfl|⟨f,a,rfl⟩
  · exact .inl rfl
  obtain ⟨k,b,c⟩ := moveFunction φ f
  refine .inr ⟨k,?_,by rw [b]; rfl⟩
  intro y
  obtain ⟨x,rfl⟩ := φ.surjective y
  rw [c,Finsupp.add_apply,moved,moved]
  exact a x

theorem geometricTransport :
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] (g : IsMetricGraph X)
    (φ : X ≃ᵢ Y), ∃ h : IsMetricGraph Y,
      genus g = genus h ∧ transportDivisor φ (canonical g) = canonical h ∧
      (∀ f : RationalFunction X, ∃ k : RationalFunction Y,
        k.val = f.val ∘ φ.symm ∧ principal k = transportDivisor φ (principal f)) ∧
      ∀ D : Divisor X, let E := transportDivisor φ D
        (∀ s, s ∈ H0 D ↔ s ∘ φ.symm ∈ H0 E) := by
  intro X Y _ _ g φ
  obtain ⟨h,a,b⟩ := moveInvariants φ g
  refine ⟨h,a,b,moveFunction φ,fun D s => ⟨moveSection φ D s,?_⟩⟩
  intro k
  have i := moveSection φ.symm _ _ k
  have d : transportDivisor φ.symm (transportDivisor φ D) = D := by
    ext x
    exact moved φ D x
  rw [d] at i
  simpa [Function.comp_def] using i

end TropicalRR.Next
