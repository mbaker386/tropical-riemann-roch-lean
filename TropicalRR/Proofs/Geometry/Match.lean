module
public import TropicalRR.Proofs.Geometry.Recognize

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable [MetricSpace X] (M N : Model X)

theorem arcInjective : Function.Injective (fun e : M.Edge => (M.edge e).openArc) := by
  intro e f eq
  dsimp only at eq
  have h : (M.edge e).run ((M.edge e).len/2) ∈ (M.edge e).openArc := ⟨_,midInt _,rfl⟩
  exact uniqueEdge (C := M.toCells) (e := e) (f := f) h (eq ▸ h)

theorem findArc (h : M.verts = N.verts) (e : M.Edge) :
    ∃ f : N.Edge, (M.edge e).openArc = (N.edge f).openArc := by
  let x := (M.edge e).run ((M.edge e).len/2)
  have hx : x ∈ (M.edge e).openArc := ⟨_,midInt _,rfl⟩
  obtain ⟨f,hf⟩ := N.cover x (by rw [← h]; exact offArc M e hx)
  exact ⟨f,by rw [← componentEq M e x hx,← componentEq N f x hf,h]⟩

theorem matching (h : M.verts = N.verts) : Nonempty (SameCells M N) := by
  choose p hp using findArc M N h
  have bij : Function.Bijective p := by
    constructor
    · intro e f eq
      apply arcInjective M
      dsimp only
      rw [hp e,hp f,eq]
    intro f
    obtain ⟨e,k⟩ := findArc N M h.symm f
    exact ⟨e,arcInjective N ((hp e).symm.trans k.symm)⟩
  choose r hr using fun e => recognize M N e (p e) (hp e)
  exact ⟨⟨h,Equiv.ofBijective p bij,r,hr⟩⟩

theorem matchingUnique : Subsingleton (SameCells M N) := by
  constructor
  rintro ⟨v,p,r,h⟩ ⟨w,q,s,k⟩
  have eq : p = q := by
    apply Equiv.ext
    intro e
    have t := (agreeMid (h e)).symm.trans (agreeMid (k e))
    exact uniqueEdge (C := N.toCells) (e := p e) (f := q e)
      ⟨_,midInt _,t⟩ ⟨_,midInt _,rfl⟩
  subst q
  have eq' : r = s := funext fun e => revUnique N.toCells (p e) (h e) (k e)
  subst s
  rfl

end Geo
open Geo

theorem sameVertices :
  ∀ {X : Type u} [MetricSpace X] (M N : Model X), M.verts = N.verts →
    Nonempty (SameCells M N) ∧ Subsingleton (SameCells M N) := by
  intro X _ M N h
  exact ⟨matching M N h,matchingUnique M N⟩

end TropicalRR
