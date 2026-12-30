module
public import TropicalRR.Proofs.Geometry.Subdivision
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable (A : Atlas X) (V : Finset X) (p : ∀ e, Partition (A.edge e).len)

/-- Retain an actual bijection from old edges with a piece number. -/
theorem splitAtlas (mark : ∀ e i, (A.edge e).run ((p e).x i) ∈ V) :
    ∃ B : Atlas X, B.verts = V ∧ ∃ σ : (Σ e : A.Edge, Fin (p e).n) ≃ B.Edge,
      ∀ e j, B.edge (σ ⟨e,j⟩) = subchart (A.edge e) (p e) j := by
  let I := Σ e : A.Edge, Fin (p e).n
  let σ := Fintype.equivFin I
  let c (i : I) := subchart (A.edge i.1) (p i.1) i.2
  let e : A.Edge := ⟨0,A.nonempty⟩
  have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨⟨e,⟨0,(p e).pos⟩⟩⟩
  have l (i : I) : (c i).src ∈ V := by unfold c; rw [subSrc]; exact mark _ _
  have r (i : I) : (c i).dst ∈ V := by unfold c; rw [subDst]; exact mark _ _
  refine ⟨⟨V,_,pos,c ∘ σ.symm,fun i => l _,fun i => r _⟩,rfl,σ,?_⟩
  intro f j
  exact congrArg c (σ.symm_apply_apply ⟨f,j⟩)

/-- No hypothesis of injectivity at the two ends of an unsplit raw edge. -/
theorem splitCells (keep : A.verts ⊆ V)
    (con : A.Connected) (cov : ∀ x, x ∉ A.verts → ∃ e, x ∈ (A.edge e).openArc)
    (dis : ∀ e f, e ≠ f → Disjoint (A.edge e).openArc (A.edge f).openArc)
    (inj : ∀ e, InjOn (A.edge e).run (A.edge e).interior)
    (mark : ∀ e i, (A.edge e).run ((p e).x i) ∈ V)
    (gap : ∀ e j, ∀ t ∈ Ioo ((p e).lo j) ((p e).hi j), (A.edge e).run t ∉ V)
    (each : ∀ e j, InjOn (A.edge e).run (Icc ((p e).lo j) ((p e).hi j))) :
    ∃ C : Cells X, C.verts = V ∧ ∃ P : Pieces A C.toAtlas,
      P.cuts = p ∧ ∀ e j, P.rev e j = false := by
  obtain ⟨B,hB,σ,hσ⟩ := splitAtlas A V p mark
  have adj (e j) : B.Adj ((A.edge e).run ((p e).lo j)) ((A.edge e).run ((p e).hi j)) :=
    ⟨σ ⟨e,j⟩,Or.inl (by rw [hσ,subSrc,subDst]; exact ⟨rfl,rfl⟩)⟩
  have conn := finerConnected con cov p adj (by rw [hB]; exact gap)
  have openEq (e j) : (B.edge (σ ⟨e,j⟩)).openArc =
      (A.edge e).run '' Ioo ((p e).lo j) ((p e).hi j) := by rw [hσ,subOpen]
  have iB : ∀ i, InjOn (B.edge i).run (B.edge i).dom := by
    intro i
    obtain ⟨⟨e,j⟩,rfl⟩ := σ.surjective i
    rw [hσ]
    have shift : ∀ s ∈ (subchart (A.edge e) (p e) j).dom,
        (p e).lo j + s ∈ Icc ((p e).lo j) ((p e).hi j) :=
      fun _ hs => ⟨le_add_of_nonneg_right hs.1,add_le_of_le_sub_left hs.2⟩
    exact fun _ hs _ ht h => add_left_cancel (each e j (shift _ hs) (shift _ ht) h)
  have off : ∀ i, Disjoint (B.edge i).openArc (↑B.verts : Set X) := by
    intro i
    obtain ⟨⟨e,j⟩,rfl⟩ := σ.surjective i
    rw [openEq,hB]
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩
    exact gap e j s hs
  have dB : ∀ i k, i ≠ k → Disjoint (B.edge i).openArc (B.edge k).openArc := by
    intro i k
    obtain ⟨⟨e,j⟩,rfl⟩ := σ.surjective i
    obtain ⟨⟨f,l⟩,rfl⟩ := σ.surjective k
    rw [openEq,openEq]
    intro ne
    apply disjoint_left.mpr
    rintro x ⟨s,hs,ex⟩ ⟨t,ht,ey⟩
    have u := inner _ j hs
    have v := inner _ l ht
    have ef : e = f := by_contra fun h => disjoint_left.mp (dis _ _ h) ⟨_,u,ex⟩ ⟨_,v,ey⟩
    subst f
    have st := inj e u v (ex.trans ey.symm)
    subst t
    exact ne (by rw [samePiece hs ht])
  have cB : ∀ x, x ∉ B.verts → ∃ i, x ∈ (B.edge i).openArc := by
    rw [hB]
    intro x hx
    obtain ⟨e,t,ht,rfl⟩ := cov x (fun h => hx (keep h))
    obtain ⟨j,lo,hi⟩ := I01.findRight (p e) ⟨ht.1.le,ht.2⟩
    refine ⟨σ ⟨e,j⟩,?_⟩
    rw [openEq]
    refine ⟨t,⟨lo.lt_of_ne ?_,hi⟩,rfl⟩
    intro h
    rw [← h] at hx
    exact hx (mark e j.castSucc)
  let P : Pieces A B := {
    keeps := hB.symm ▸ keep
    cuts := p
    index := σ
    rev := fun _ _ => false
    length_eq := by intro e j; rw [hσ]; rfl
    eq_on := by intro e j t _; rw [hσ]; rfl }
  exact ⟨⟨B,iB,off,dB,cB,conn⟩,hB,P,rfl,fun _ _ => rfl⟩

end Geo
end TropicalRR
