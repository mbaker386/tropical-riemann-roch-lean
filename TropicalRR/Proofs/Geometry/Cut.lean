module
public import TropicalRR.Proofs.Geometry.CutCells
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

open scoped Classical

theorem sortMarks {L : ℝ} (hL : 0 < L) (T : Finset ℝ)
    (left : 0 ∈ T) (right : L ∈ T) (range : ∀ t ∈ T, t ∈ Icc 0 L) :
    ∃ p : Partition L, (∀ i, p.x i ∈ T) ∧
      ∀ j, ∀ t ∈ Ioo (p.lo j) (p.hi j), t ∉ T := by
  let n := T.card - 1
  have size : 1 < T.card := Finset.one_lt_card.mpr ⟨_,left,_,right,hL.ne⟩
  have h : T.card = n+1 := by dsimp [n]; omega
  let f := T.orderEmbOfFin h
  have sur (t : ℝ) (ht : t ∈ T) : ∃ i, f i = t := by
    change t ∈ Set.range (T.orderEmbOfFin h)
    rwa [Finset.range_orderEmbOfFin]
  have lo : f 0 = 0 := by
    obtain ⟨i,hi⟩ := sur _ left
    exact le_antisymm ((f.monotone (Fin.zero_le i)).trans_eq hi)
      (range _ (T.orderEmbOfFin_mem h 0)).1
  have hi : f (Fin.last n) = L := by
    obtain ⟨i,hi⟩ := sur _ right
    exact le_antisymm (range _ (T.orderEmbOfFin_mem h _)).2
      (hi.symm.trans_le (f.monotone (Fin.le_last i)))
  refine ⟨⟨n,by dsimp [n]; omega,f,lo,hi,f.strictMono⟩,T.orderEmbOfFin_mem h,?_⟩
  rintro j t ⟨a,b⟩ ht
  obtain ⟨i,rfl⟩ := sur _ ht
  have a' : j.val < i.val := f.lt_iff_lt.mp (show f j.castSucc < f i from a)
  have b' : i.val < j.val+1 := f.lt_iff_lt.mp (show f i < f j.succ from b)
  omega

theorem marks (c : Chart X) (V : Finset X) (inj : InjOn c.run c.dom)
    (l : c.src ∈ V) (r : c.dst ∈ V) :
    ∃ p : Partition c.len, (∀ i, c.run (p.x i) ∈ V) ∧
      ∀ j, ∀ t ∈ Ioo (p.lo j) (p.hi j), c.run t ∉ V := by
  let S := c.dom ∩ c.run ⁻¹' (V : Set X)
  have finite : S.Finite := V.finite_toSet.of_injOn (f := c.run)
    (fun _ h => h.2) (inj.mono inter_subset_left)
  obtain ⟨p,points,gap⟩ := sortMarks c.pos finite.toFinset
    (finite.mem_toFinset.mpr ⟨zeroDom _,l⟩) (finite.mem_toFinset.mpr ⟨lenDom _,r⟩)
    (fun _ ht => (finite.mem_toFinset.mp ht).1)
  refine ⟨p,fun i => (finite.mem_toFinset.mp (points i)).2,?_⟩
  exact fun j t ht hv => gap j t ht
    (finite.mem_toFinset.mpr ⟨Ioo_subset_Icc_self (inner p j ht),hv⟩)

end Geo
open Geo
open scoped Classical

theorem cut :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (S : Finset X),
    ∃ N : Model X, N.verts = M.verts ∪ S ∧
      ∃ C : CutData M N, (∀ e j, C.rev e j = false) ∧
        ∀ e, (∑ j, (N.edge (C.index ⟨e,j⟩)).len) = (M.edge e).len := by
  intro X _ M S
  let V := M.verts ∪ S
  have keep : M.verts ⊆ V := Finset.subset_union_left
  choose p h using fun e => marks (M.edge e) V (M.inj e)
    (keep (M.left_mem e)) (keep (M.right_mem e))
  obtain ⟨C,hC,P,_,rev⟩ := splitCells M.toAtlas V p keep M.connected M.cover M.disjoint
    (fun e => (M.inj e).mono Ioo_subset_Icc_self) (fun e => (h e).1) (fun e => (h e).2)
    (fun e j => (M.inj e).mono (Icc_subset_Icc (I01.bounds (p e) j).1 (I01.bounds (p e) j).2.2))
  have met := (pieceMetric P (linked M.toCells) (linked C)).mp M.pathMetric
  exact ⟨⟨C,met⟩,hC,P,rev,sumLength P⟩

end TropicalRR
