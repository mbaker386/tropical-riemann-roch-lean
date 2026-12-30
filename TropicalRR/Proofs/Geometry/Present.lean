module
public import TropicalRR.Proofs.Geometry.Induce
public import TropicalRR.Proofs.Geometry.Realize

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

open scoped Classical
open Presentation

def rawNumber (P : Presentation) : Fin P.nv ≃ ↥P.atlas.verts := by
  let f (i : Fin P.nv) : ↥P.atlas.verts :=
    ⟨.vertex i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · exact fun i j eq => Point.vertex.inj (congrArg Subtype.val eq)
  rintro ⟨x,h⟩
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
  exact ⟨i,Subtype.ext eq⟩

theorem rawNumVal (P : Presentation) (i : Fin P.nv) :
    (rawNumber P i).val = Point.vertex i := rfl

variable [MetricSpace X] (M : Model X)

theorem numberedPaths (n : M.Vertex ≃ Fin (Fintype.card M.Vertex))
    (i j : Fin (Fintype.card M.Vertex)) :
    Relation.ReflTransGen (fun a b => ∃ e,
      (n (M.start e) = a ∧ n (M.finish e) = b) ∨
      (n (M.finish e) = a ∧ n (M.start e) = b)) i j := by
  let number (x : X) := if h : x ∈ M.verts then n ⟨x,h⟩ else i
  have eq (x : M.Vertex) : number x.val = n x := by simp [number,x.property]
  obtain ⟨a,ha⟩ := n.surjective i
  obtain ⟨b,hb⟩ := n.surjective j
  rw [← ha,← hb,← eq,← eq]
  refine Relation.ReflTransGen.lift number ?_ _ _ (M.connected _ a.property _ b.property)
  rintro x y ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨e,.inl ⟨(eq _).symm,(eq _).symm⟩⟩
  exact ⟨e,.inr ⟨(eq _).symm,(eq _).symm⟩⟩

def present (n : M.Vertex ≃ Fin (Fintype.card M.Vertex)) : Presentation where
  nv := Fintype.card M.Vertex
  ne := M.size
  nonempty := M.nonempty
  tail e := n (M.start e)
  head e := n (M.finish e)
  len e := (M.edge e).len
  pos e := (M.edge e).pos
  connected := numberedPaths M n

end Geo
open Geo

theorem presentationOfModel :
  ∀ {X : Type u} [MetricSpace X] (M : Model X),
    ∃ (P : Presentation) (d : MetricSpace P.Point),
      letI : MetricSpace P.Point := d
      (∀ e, P.tail e ≠ P.head e) ∧ P.atlas.MetricByChains ∧
      ∃ (N : Model P.Point) (φ : P.Point ≃ᵢ X), N.toAtlas = P.atlas ∧ CarriesCells φ N M := by
  intro X _ M
  let n := Fintype.equivFin M.Vertex
  let P := present M n
  have loopless : ∀ e, P.tail e ≠ P.head e := by
    intro e eq
    have u : M.start e = M.finish e := n.injective eq
    exact endsNe M.toCells e (congrArg Subtype.val u)
  let C := rawCells P loopless
  let _ := chainMetric C
  let N : Model P.Point := ⟨C,installed C⟩
  let τ : N.Vertex ≃ M.Vertex := (rawNumber P).symm.trans n.symm
  let σ : N.Edge ≃ M.Edge := Equiv.refl _
  have a (e : N.Edge) : τ (N.start e) = M.start e := by
    apply n.symm_apply_eq.mpr
    apply (rawNumber P).symm_apply_eq.mpr
    exact Subtype.ext ((rawZero P e).trans (rawNumVal P _).symm)
  have b (e : N.Edge) : τ (N.finish e) = M.finish e := by
    apply n.symm_apply_eq.mpr
    apply (rawNumber P).symm_apply_eq.mpr
    exact Subtype.ext ((rawLen P e).trans (rawNumVal P _).symm)
  obtain ⟨φ,v,charts⟩ := induceIsometry N M τ σ (fun _ => false)
    (fun e => ⟨congrArg Subtype.val (a e),congrArg Subtype.val (b e),rfl⟩)
  refine ⟨P,chainMetric C,loopless,installed C,N,φ,rfl,?_,σ,fun _ => false,charts⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have h : φ y = (τ ⟨y,hy⟩).val := v ⟨y,hy⟩
    rw [h]
    exact (τ ⟨y,hy⟩).property
  intro hx
  obtain ⟨z,hz⟩ := τ.surjective ⟨x,hx⟩
  exact ⟨z.val,z.property,(v z).trans (congrArg Subtype.val hz)⟩

end TropicalRR
