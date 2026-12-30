module
public import TropicalRR.Proofs.Geometry.Mapping

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable {Y : Type v} [MetricSpace X] [MetricSpace Y]

theorem pushed (φ : X ≃ᵢ Y) (M : Model X) :
    ∃ C : Cells Y, φ '' (M.verts : Set X) = (C.verts : Set Y) ∧
      ∃ σ : M.Edge ≃ C.Edge, ∀ e, C.edge (σ e) = (M.edge e).push φ := by
  classical
  let B : Atlas Y := {
    verts := M.verts.image φ
    size := M.size
    nonempty := M.nonempty
    edge := fun e => (M.edge e).push φ
    left_mem := fun e => Finset.mem_image_of_mem _ (M.left_mem e)
    right_mem := fun e => Finset.mem_image_of_mem _ (M.right_mem e) }
  have v : φ '' (M.verts : Set X) = (B.verts : Set Y) := Finset.coe_image.symm
  have inj (e) : InjOn (B.edge e).run (B.edge e).dom :=
    fun _ hs _ ht h => M.inj e hs ht (φ.injective h)
  have off (e) : Disjoint (B.edge e).openArc (↑B.verts : Set Y) := by
    rw [← v]
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨x,hx,h⟩
    exact notVertex M.toCells e hs ((φ.injective h) ▸ hx)
  have dis (e f) (ne : e ≠ f) : Disjoint (B.edge e).openArc (B.edge f).openArc := by
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,h⟩
    exact disjoint_left.mp (M.disjoint e f ne) ⟨_,hs,rfl⟩ ⟨_,ht,φ.injective h⟩
  have cov (y : Y) (hy : y ∉ B.verts) : ∃ e, y ∈ (B.edge e).openArc := by
    obtain ⟨x,rfl⟩ := φ.surjective y
    obtain ⟨e,s,hs,rfl⟩ := M.cover x (fun h => hy (Finset.mem_image_of_mem φ h))
    exact ⟨e,s,hs,rfl⟩
  have con : B.Connected := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    refine Relation.ReflTransGen.lift (p := B.Adj) φ ?_ a b (M.connected a ha b hb)
    rintro i j ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨e,.inl ⟨rfl,rfl⟩⟩
    exact ⟨e,.inr ⟨rfl,rfl⟩⟩
  exact ⟨⟨B,inj,off,dis,cov,con⟩,v,Equiv.refl _,fun _ => rfl⟩

end Geo
open Geo

theorem pushCells :
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (φ : X ≃ᵢ Y) (M : Model X), ∃ N : Model Y, CarriesCells φ M N := by
  intro X Y _ _ φ M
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
  exact ⟨⟨C,(characterize (linked C)).mpr test⟩,v,σ,fun _ => false,eq⟩

end TropicalRR
