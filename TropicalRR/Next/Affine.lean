module
public import TropicalRR.Next.Signed
public import TropicalRR.Proofs.Geometry.Topology
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open TropicalRR.Interval

variable [MetricSpace X] {M N : Model X} {f : X → ℝ} {m : M.Edge → ℤ}

theorem induceAffine (C : CutData M N) (k : ∀ e, Fin (C.cuts e).n → ℤ)
    (A : ∀ e, AffinePieces (C.cuts e) (k e) (f ∘ (M.edge e).run)) :
    ∃ n, AffineOnModel N f n ∧
      divOn N n = ∑ e, pieceDivisor (M.edge e) (C.cuts e) (k e) := by
  let w (i : Σ e, Fin (C.cuts e).n) := signed (C.rev i.1 i.2) (k i.1 i.2)
  let n := w ∘ C.index.symm
  have eq (e j) : signed (C.rev e j) (n (C.index ⟨e,j⟩)) = k e j := by
    exact (congrArg (signed (C.rev e j)) (congrArg w (C.index.symm_apply_apply ⟨e,j⟩))).trans
      (signedTwice _ _)
  exact ⟨n,(signedPieces C f n k eq).mpr A,signedSum C n k eq⟩

theorem refineAffine (C : CutData M N) (h : AffineOnModel M f m) :
    ∃ n, AffineOnModel N f n ∧ divOn N n = divOn M m := by
  have pieces (e) : AffinePieces (C.cuts e) (fun _ => m e) (f ∘ (M.edge e).run) := by
    intro j t ht
    obtain ⟨a,b,c⟩ := I01.bounds (C.cuts e) j
    simp only [Function.comp_apply,h e t ⟨a.trans ht.1,ht.2.trans c⟩,
      h e _ ⟨a,b.le.trans c⟩]
    ring
  obtain ⟨n,A,B⟩ := induceAffine C (fun e _ => m e) pieces
  exact ⟨n,A,by simpa only [constantPieces,divOn] using B⟩

theorem slopeUnique {n : M.Edge → ℤ} (a : AffineOnModel M f m)
    (b : AffineOnModel M f n) : m = n := by
  funext e
  have k := add_left_cancel ((a e _ (lenDom _)).symm.trans (b e _ (lenDom _)))
  exact_mod_cast mul_right_cancel₀ (M.edge e).pos.ne' k

theorem witnessEq {n : N.Edge → ℤ} (a : AffineOnModel M f m) (b : AffineOnModel N f n) :
    divOn M m = divOn N n := by
  obtain ⟨P,_,⟨C⟩,⟨D⟩⟩ := commonRefinement M N
  obtain ⟨k,A,h⟩ := refineAffine C a
  obtain ⟨l,B,g⟩ := refineAffine D b
  rw [← h,← g,slopeUnique A B]

theorem affineContinuous (h : AffineOnModel M f m) : Continuous f := by
  rw [continuous_def]
  intro U op
  apply (chartTopology M _).mpr
  intro e
  have eq : f ∘ (M.edge e).param = fun s => f (M.edge e).src + (m e : ℝ)*s.val :=
    funext fun s => h e _ s.property
  rw [← preimage_comp,eq]
  exact op.preimage (continuous_const.add (continuous_const.mul continuous_subtype_val))

theorem principalEq (g : RationalFunction X) (h : AffineOnModel M g.val m) :
    principal g = divOn M m := witnessEq g.property.choose_spec.choose_spec h

theorem onModel (M : Model X) (g : RationalFunction X) :
    ∃ D : M.Edge → Divisor X,
      (∀ e, HasPieceDivisor (M.edge e) (g.val ∘ (M.edge e).run) (D e)) ∧
      principal g = ∑ e, D e := by
  obtain ⟨N,n,h⟩ := g.property
  obtain ⟨P,_,⟨C⟩,⟨B⟩⟩ := commonRefinement M N
  obtain ⟨k,A,_⟩ := refineAffine B h
  let s := fun e j => signed (C.rev e j) (k (C.index ⟨e,j⟩))
  exact ⟨_,fun e => ⟨C.cuts e,s e,(signedPieces C g.val k s (fun _ _ => rfl)).mp A e,rfl⟩,
    (principalEq g A).trans (signedSum C k s (fun _ _ => rfl))⟩

theorem onEdge (M : Model X) (g : RationalFunction X) (e : M.Edge) :
    IntegralPL (M.edge e).len (g.val ∘ (M.edge e).run) := by
  obtain ⟨_,h,_⟩ := onModel M g
  obtain ⟨p,n,a,_⟩ := h e
  exact ⟨p,n,a⟩

end TropicalRR.Next
