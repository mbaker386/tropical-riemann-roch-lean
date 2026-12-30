module
public import TropicalRR.Proofs.Geometry.Match

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable {Y : Type v}

theorem pullLip {A : Atlas X} {B : Atlas Y} (φ : X → Y) (σ : A.Edge ≃ B.Edge)
    (r : A.Edge → Bool)
    (eq : ∀ e, ((A.edge e).push φ).Agrees ((B.edge (σ e)).orient (r e))) (h : Y → ℝ) :
    A.EdgeLip (h ∘ φ) ↔ B.EdgeLip h := by
  have same (e : A.Edge) : Short (A.edge e) (h ∘ φ) ↔ Short (B.edge (σ e)) h := by
    rw [← shortOrient _ h (r e)]
    have dom : (A.edge e).dom = ((B.edge (σ e)).orient (r e)).dom :=
      congrArg (Icc (0 : ℝ)) (eq e).1
    have a (s) (hs : s ∈ (A.edge e).dom) :
        φ ((A.edge e).run s) = ((B.edge (σ e)).orient (r e)).run s := (eq e).2 s hs
    constructor
    · intro H s hs t ht
      rw [← dom] at hs ht
      rw [← a _ hs,← a _ ht]
      exact H _ hs _ ht
    intro H s hs t ht
    simp only [Function.comp_apply,a _ hs,a _ ht]
    exact H s (dom ▸ hs) t (dom ▸ ht)
  rw [edgeIff,edgeIff]
  constructor
  · intro H f
    obtain ⟨e,rfl⟩ := σ.surjective f
    exact (same e).mp (H e)
  exact fun H e => (same e).mpr (H _)

variable [MetricSpace X] [MetricSpace Y]
variable (M : Model X) (N : Model Y) (τ : M.Vertex ≃ N.Vertex)
    (σ : M.Edge ≃ N.Edge) (r : M.Edge → Bool)

theorem realizeMap (H : ∀ e, let d := (N.edge (σ e)).orient (r e)
    (τ (M.start e)).val = d.src ∧ (τ (M.finish e)).val = d.dst ∧ (M.edge e).len = d.len) :
    ∃ φ : X → Y, (∀ x : M.Vertex, φ x.val = (τ x).val) ∧
    ∀ e, ((M.edge e).push φ).Agrees ((N.edge (σ e)).orient (r e)) := by
  classical
  let b (x : X) := if h : x ∈ M.verts then (τ ⟨x,h⟩).val else (N.edge ⟨0,N.nonempty⟩).src
  have v (x : M.Vertex) : b x.val = (τ x).val := by simp [b,x.property]
  let g (e : M.Edge) := ((N.edge (σ e)).orient (r e)).run
  have l (e : M.Edge) : g e 0 = b (M.edge e).src :=
    (H e).1.symm.trans (v (M.start e)).symm
  have u (e : M.Edge) : g e (M.edge e).len = b (M.edge e).dst := by
    rw [(H e).2.2]
    exact (H e).2.1.symm.trans (v (M.finish e)).symm
  obtain ⟨φ,hφ,k⟩ := paste M.toCells b g l u
  exact ⟨φ,fun x => (hφ _ x.property).trans (v x),fun e => ⟨(H e).2.2,k e⟩⟩

theorem mapBound (φ : X → Y)
    (eq : ∀ e, ((M.edge e).push φ).Agrees ((N.edge (σ e)).orient (r e))) (x y : X) :
    dist (φ x) (φ y) ≤ dist x y := by
  have a := (pullLip φ σ r eq _).mpr (distEdge N (φ y))
  have b := lipIff.mp ((modelTest M _).mpr a) x y
  simpa only [Function.comp_apply,dist_self,sub_zero,abs_of_nonneg dist_nonneg,dist_comm (φ y)] using b

theorem inverseCharts (φ : X → Y) (ψ : Y → X)
    (f : ∀ e, ((M.edge e).push φ).Agrees ((N.edge (σ e)).orient (r e)))
    (g : ∀ i, ((N.edge i).push ψ).Agrees ((M.edge (σ.symm i)).orient (r (σ.symm i)))) :
    Function.LeftInverse ψ φ := by
  intro x
  obtain ⟨e,s,hs,rfl⟩ := arcCover M.toCells x
  have b := g (σ e)
  rw [σ.symm_apply_apply] at b
  have a := f e
  change (M.edge e).len = _ ∧ (∀ s ∈ (M.edge e).dom, φ _ = _) at a
  change (N.edge (σ e)).len = _ ∧ (∀ t ∈ (N.edge (σ e)).dom, ψ _ = _) at b
  rw [a.2 _ hs]
  have L := a.1.trans (orientLen _ _)
  have ht : s ∈ (N.edge (σ e)).dom := ⟨hs.1,hs.2.trans_eq L⟩
  cases h : r e
  · have u := b.2 _ ht
    rw [h] at u
    exact u
  have u := b.2 _ (flipDom _ ht)
  rw [h] at u
  change ψ ((N.edge (σ e)).run ((N.edge (σ e)).len-s)) =
    (M.edge e).run ((M.edge e).len-((N.edge (σ e)).len-s)) at u
  rw [L,sub_sub_cancel] at u
  exact u

end Geo
end TropicalRR
