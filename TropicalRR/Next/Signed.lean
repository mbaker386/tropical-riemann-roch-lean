module
public import TropicalRR.Next.Models
public import TropicalRR.Interval
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open TropicalRR.Interval

def signed (b : Bool) (m : ℤ) := if b then -m else m

theorem signedTwice (b : Bool) (m : ℤ) : signed b (signed b m) = m := by
  cases b <;> simp [signed]

def LinearEdge (f : X → ℝ) (c : Chart X) (m : ℤ) : Prop :=
  ∀ s ∈ c.dom, f (c.run s) = f c.src + (m : ℝ)*s

theorem linearOrient (f : X → ℝ) (c : Chart X) (b : Bool) (m : ℤ) :
    LinearEdge f (c.orient b) (signed b m) ↔ LinearEdge f c m := by
  cases b
  · rfl
  change LinearEdge f c.flip (-m) ↔ _
  constructor
  · intro h s hs
    have k := h (c.len-s) (flipDom c hs)
    have z := h c.len (lenDom _)
    simp only [Chart.flip,Chart.src,sub_sub_cancel,sub_self,Int.cast_neg] at k z
    unfold Chart.src
    rw [k,z]
    ring
  intro h s hs
  rw [flipSrc]
  change f (c.run (c.len-s)) = f (c.run c.len) + _
  rw [h _ (flipDom c hs),h _ (lenDom _),Int.cast_neg]
  ring

theorem contribOrient (c : Chart X) (b : Bool) (m : ℤ) :
    contribution (c.orient b).src (c.orient b).dst (signed b m) =
      contribution c.src c.dst m := by
  cases b
  · rfl
  change contribution c.flip.src c.flip.dst (-m) = _
  rw [flipSrc,flipDst]
  simp [contribution,Finsupp.single_neg,sub_eq_add_neg,add_comm]

variable [MetricSpace X] {M N : Model X} (C : CutData M N)

theorem subStart (e : M.Edge) (j : Fin (C.cuts e).n) :
    ((N.edge (C.index ⟨e,j⟩)).orient (C.rev e j)).src = (M.edge e).run ((C.cuts e).lo j) := by
  have p := (I01.bounds (C.cuts e) j).2.1
  simpa only [Chart.src,add_zero] using C.eq_on e j 0 ⟨le_rfl,sub_nonneg.mpr p.le⟩

theorem subFinish (e : M.Edge) (j : Fin (C.cuts e).n) :
    ((N.edge (C.index ⟨e,j⟩)).orient (C.rev e j)).dst = (M.edge e).run ((C.cuts e).hi j) := by
  have p := (I01.bounds (C.cuts e) j).2.1
  unfold Chart.dst
  rw [orientLen,C.length_eq,C.eq_on e j ((C.cuts e).width j) ⟨sub_nonneg.mpr p.le,le_rfl⟩]
  simp only [Partition.width,add_sub_cancel]

theorem signedPieces (f : X → ℝ) (m : N.Edge → ℤ) (k : ∀ e, Fin (C.cuts e).n → ℤ)
    (h : ∀ e j, signed (C.rev e j) (m (C.index ⟨e,j⟩)) = k e j) :
    AffineOnModel N f m ↔
      ∀ e, AffinePieces (C.cuts e) (k e) (f ∘ (M.edge e).run) := by
  constructor
  · intro A e j t ht
    have L := (linearOrient f _ (C.rev e j) _).mpr (A (C.index ⟨e,j⟩))
    rw [h] at L
    have p : t - (C.cuts e).lo j ∈ Icc 0 ((C.cuts e).width j) :=
      ⟨sub_nonneg.mpr ht.1,sub_le_sub ht.2 le_rfl⟩
    have q := L _ (by rw [Chart.dom,orientLen,C.length_eq]; exact p)
    rw [subStart C,C.eq_on e j _ p,add_sub_cancel] at q
    exact q
  intro A i
  obtain ⟨⟨e,j⟩,rfl⟩ := C.index.surjective i
  apply (linearOrient f _ (C.rev e j) _).mp
  rw [h]
  intro t ht
  rw [Chart.dom,orientLen,C.length_eq] at ht
  have q := A e j ((C.cuts e).lo j + t)
    ⟨le_add_of_nonneg_right ht.1,add_le_of_le_sub_left ht.2⟩
  rw [subStart C,C.eq_on e j _ ht]
  simpa only [Function.comp_apply,add_sub_cancel_left] using q

theorem signedSum (m : N.Edge → ℤ) (k : ∀ e, Fin (C.cuts e).n → ℤ)
    (h : ∀ e j, signed (C.rev e j) (m (C.index ⟨e,j⟩)) = k e j) :
    divOn N m = ∑ e, pieceDivisor (M.edge e) (C.cuts e) (k e) := by
  rw [divOn,sumPieces M C]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro j _
  rw [← contribOrient _ (C.rev e j),h,subStart C,subFinish C]

omit [MetricSpace X] in
theorem constantPieces (c : Chart X) (p : Partition c.len) (m : ℤ) :
    pieceDivisor c p (fun _ => m) = contribution c.src c.dst m := by
  let v := fun i => Finsupp.single (c.run (p.x i)) m
  have h := (Fin.sum_univ_succ v).symm.trans (Fin.sum_univ_castSucc v)
  change ∑ j : Fin p.n, (v j.succ - v j.castSucc) = _
  rw [Finset.sum_sub_distrib]
  have e : v (Fin.last p.n) - v 0 = contribution c.src c.dst m := by
    simp only [v,p.last,p.first,contribution,Chart.src,Chart.dst]
  rw [← e,sub_eq_sub_iff_add_eq_add,add_comm _ (v 0),h,add_comm]

end TropicalRR.Next
