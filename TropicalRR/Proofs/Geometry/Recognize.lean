module
public import TropicalRR.Proofs.Geometry.Components
public import TropicalRR.Proofs.Geometry.Pieces
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

theorem flipSrc (c : Chart X) : c.flip.src = c.dst := by simp [Chart.src,Chart.flip,Chart.dst]
theorem flipDst (c : Chart X) : c.flip.dst = c.src := by simp [Chart.src,Chart.flip,Chart.dst]

theorem agreeSrc {c d : Chart X} (h : c.Agrees d) : c.src = d.src :=
  h.2 _ (zeroDom c)

theorem agreeMid {c d : Chart X} {r : Bool} (h : c.Agrees (d.orient r)) :
    c.run (c.len/2) = d.run (d.len/2) := by
  rw [h.2 _ (Ioo_subset_Icc_self (midInt _)),h.1]
  cases r
  · rfl
  change d.run (d.len - d.len/2) = _
  congr 1
  linarith

theorem revUnique (C : Cells X) (e : C.Edge) {c : Chart X} {r s : Bool}
    (h : c.Agrees ((C.edge e).orient r)) (k : c.Agrees ((C.edge e).orient s)) : r = s := by
  have eq := (agreeSrc h).symm.trans (agreeSrc k)
  cases r <;> cases s
  · rfl
  · change (C.edge e).src = (C.edge e).flip.src at eq
    exact (endsNe C e (eq.trans (flipSrc _))).elim
  · change (C.edge e).flip.src = (C.edge e).src at eq
    exact (endsNe C e (eq.symm.trans (flipSrc _))).elim
  rfl

variable [MetricSpace X] (M N : Model X) (e : M.Edge) (f : N.Edge)

theorem orderedEnds (eq : (M.edge e).openArc = (N.edge f).openArc) :
    ((M.edge e).src = (N.edge f).src ∧ (M.edge e).dst = (N.edge f).dst) ∨
    ((M.edge e).src = (N.edge f).dst ∧ (M.edge e).dst = (N.edge f).src) := by
  have cl : (M.edge e).closedArc = (N.edge f).closedArc := by
    rw [← closureArc M e,← closureArc N f,eq]
  have h : ∀ x ∈ (M.edge e).closedArc, x ∉ (M.edge e).openArc →
      x = (N.edge f).src ∨ x = (N.edge f).dst := by
    rw [cl,eq]
    exact fun _ a b => diffEnds a b
  rcases h _ ⟨0,zeroDom _,rfl⟩ (srcOutside M e) with a|a <;>
    rcases h _ ⟨_,lenDom _,rfl⟩ (dstOutside M e) with b|b
  · exact (endsNe M.toCells e (a.trans b.symm)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  exact (endsNe M.toCells e (a.trans b.symm)).elim

theorem recoverRev {s : ℝ} (hs : s ∈ (M.edge e).dom) :
    let c := M.edge e
    let x := c.run s
    c.len-s = if dist c.dst x ≤ dist c.src x then dist c.dst x else c.len - dist c.src x := by
  dsimp only
  obtain ⟨ht,h⟩ := coords M e hs
  split_ifs at h ⊢ <;> try linarith
  have eq := le_antisymm (show dist (M.edge e).src ((M.edge e).run s) ≤
    dist (M.edge e).dst ((M.edge e).run s) from by assumption) (by assumption)
  linarith [ht.mp eq]

theorem recognize (eq : (M.edge e).openArc = (N.edge f).openArc) :
    ∃ r, (M.edge e).Agrees ((N.edge f).orient r) := by
  have cl : (M.edge e).closedArc = (N.edge f).closedArc := by
    rw [← closureArc M e,← closureArc N f,eq]
  let z := (M.edge e).run ((M.edge e).len/2)
  have hz : z ∈ (M.edge e).closedArc := ⟨_,Ioo_subset_Icc_self (midInt _),rfl⟩
  have h' : z ∈ (N.edge f).closedArc := cl ▸ hz
  have tie := (midTie M e z hz).mpr rfl
  have len : (M.edge e).len = 2 * dist (M.edge e).src z := midLen M e
  rcases orderedEnds M N e f eq with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at tie
    have L : (M.edge e).len = (N.edge f).len := by
      rw [len,a,(midTie N f z h').mp tie,← midLen N f]
    refine ⟨false,L,?_⟩
    intro s hs
    obtain ⟨t,ht,q⟩ := (show (M.edge e).run s ∈ (N.edge f).closedArc from
      cl ▸ (show (M.edge e).run s ∈ (M.edge e).closedArc from ⟨s,hs,rfl⟩))
    have k := (coords M e hs).2
    rw [a,b,← q,L] at k
    have st := k.trans (coords N f ht).2.symm
    rw [← q,st]
    rfl
  rw [a,b] at tie
  have L : (M.edge e).len = (N.edge f).len := by
    rw [len,a,tie,(midTie N f z h').mp tie.symm,← midLen N f]
  refine ⟨true,L,?_⟩
  intro s hs
  obtain ⟨t,ht,q⟩ := (show (M.edge e).run s ∈ (N.edge f).closedArc from
    cl ▸ (show (M.edge e).run s ∈ (M.edge e).closedArc from ⟨s,hs,rfl⟩))
  have k := (coords M e hs).2
  rw [a,b,← q,L] at k
  have st := k.trans (recoverRev N f ht).symm
  change (M.edge e).run s = (N.edge f).run ((N.edge f).len-s)
  rw [← q,st,sub_sub_cancel]

end Geo
open Geo

theorem chartUniqueness :
  ∀ {X : Type u} [MetricSpace X] (M N : Model X) (e : M.Edge) (f : N.Edge),
    (M.edge e).openArc = (N.edge f).openArc →
    ∃! rev : Bool, (M.edge e).Agrees ((N.edge f).orient rev) := by
  intro X _ M N e f h
  obtain ⟨r,k⟩ := recognize M N e f h
  exact ⟨r,k,fun _ l => revUnique N.toCells f l k⟩

end TropicalRR
