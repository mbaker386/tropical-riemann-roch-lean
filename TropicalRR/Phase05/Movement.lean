module
public import TropicalRR.Phase05.Propagation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {D : Divisor X} {M : Submodule T (X → T)} {k : ℕ}

theorem noEmptySample (g : IsMetricGraph X) {u : X → ℝ} (m : tropicalize u ∈ M) (A : Finset X) :
    ¬ SampleWorks M (tropicalize u) 0 A := by
  rintro ⟨_,_,h⟩
  obtain ⟨x⟩ := graphPoint g
  have e := tropLe.mp (h _ (minusMem m 1) (fun i => Fin.elim0 i)) x
  linarith

theorem moveTuple (g : IsMetricGraph X) (A : Finset X) (p : Fin k ↪ X)
    {E : Divisor X} (avoid : ∀ i, p i ∉ E.support) :
    ∃ r : Fin k ↪ X, (∀ i, r i ∉ A) ∧ ∀ i, r i ∈ connectedComponentIn (supp E)ᶜ (p i) := by
  let _ := localModel (Classical.choice g)
  let V := {w : Fin k → X | ∀ i, w i ∈ connectedComponentIn (supp E)ᶜ (p i)}
  have h : IsOpen V := by
    unfold V
    rw [Set.ofPred_forall]
    have o : IsOpen (supp E)ᶜ := E.support.finite_toSet.isClosed.isOpen_compl
    exact isOpen_iInter_of_finite fun i => o.connectedComponentIn.preimage (continuous_apply i)
  obtain ⟨r,w,a⟩ := freshTuple g A h ⟨p,fun i => mem_connectedComponentIn (avoid i)⟩
  exact ⟨r,a,w⟩

theorem singleException :
  ∀ {Y : Type u} [MetricSpace Y], IsMetricGraph Y →
    ∀ (D : Divisor Y) (M : Submodule T (Y → T)), (↑M : Set (Y → T)) ⊆ H0 D →
    ∀ (u : RationalFunction Y), FiniteSection D u → tropicalize u.val ∈ M → ∀ k : ℕ,
      (∀ A, SampleWorks M (tropicalize u.val) k A) ↔
      SampleWorks M (tropicalize u.val) k (D + principal u).support := by
  intro Y _ g D M sub u _ m k
  refine ⟨fun h => h _,?_⟩
  intro h A
  by_cases z : k = 0
  · subst k
    exact (noEmptySample g m _ h).elim
  let _ : Nonempty (Fin k) := ⟨⟨0,Nat.pos_of_ne_zero z⟩⟩
  obtain ⟨p,off,w⟩ := h
  obtain ⟨r,a,comp⟩ := moveTuple g A p off
  refine ⟨r,a,(tupleMinimum g sub m r).mpr ?_⟩
  intro f hf
  obtain ⟨i,b⟩ := (tupleMinimum g sub m p).mp w f hf
  obtain ⟨l,hl,rfl⟩ := realSection g sub hf
  obtain ⟨v,e,_,hv⟩ := differenceSection u hl
  have L := spreadMinimum hv (off i) (by rw [e]; exact b) (comp i)
  rw [e] at L
  exact ⟨i,L⟩

end TropicalRR.After026
