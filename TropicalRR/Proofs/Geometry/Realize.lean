module
public import TropicalRR.Proofs.Geometry.Raw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

open scoped Classical

theorem onePartition (L : ℝ) (h : 0 < L) :
    ∃ p : Partition L, p.n = 1 ∧ ∀ i, p.x i = 0 ∨ p.x i = L := by
  let f (i : Fin 2) : ℝ := if i.val = 0 then 0 else L
  have m : StrictMono f := by
    intro i j a
    have b : i.val = 0 := by omega
    have c : j.val ≠ 0 := by omega
    simpa only [f,ite_eq_left b,ite_eq_right c] using h
  exact ⟨⟨1,by decide,f,rfl,rfl,m⟩,rfl,fun i => by change f i = 0 ∨ f i = L; unfold f; split <;> simp⟩

theorem twoPartition (L : ℝ) (h : 0 < L) :
    ∃ p : Partition L, p.n = 2 ∧ (∀ i, p.x i = 0 ∨ p.x i = L ∨ p.x i = L/2) ∧
      ∀ j, (p.hi j = L/2 ∨ p.lo j = L/2) := by
  let f (i : Fin 3) : ℝ := if i.val = 0 then 0 else if i.val = 1 then L/2 else L
  have m : StrictMono f := by
    intro i j a
    unfold f
    split_ifs <;> first | omega | linarith
  refine ⟨⟨2,by decide,f,rfl,rfl,m⟩,rfl,?_,?_⟩
  · intro i
    change f i = 0 ∨ f i = L ∨ f i = L/2
    unfold f
    split_ifs <;> simp
  intro j
  change f j.succ = L/2 ∨ f j.castSucc = L/2
  by_cases b : j.val = 0
  · left; simp [f,b]
  right
  have limit : j.val < 2 := j.isLt
  have c : j.val = 1 := by omega
  simp only [f,Fin.val_castSucc,ite_eq_right b,ite_eq_left c]

variable (P : Presentation)

theorem rawMarks (e : Fin P.ne) :
    ∃ p : Partition (P.len e),
      p.n = (if P.tail e = P.head e then 2 else 1) ∧
      (∀ i, (P.atlas.edge e).run (p.x i) ∈ P.splitVertices) ∧
      (P.tail e = P.head e → ∀ j, p.hi j = P.len e/2 ∨ p.lo j = P.len e/2) := by
  have left : (P.atlas.edge e).run 0 ∈ P.splitVertices :=
    Finset.mem_union_left _ (P.atlas.left_mem e)
  have right : (P.atlas.edge e).run (P.len e) ∈ P.splitVertices :=
    Finset.mem_union_left _ (P.atlas.right_mem e)
  by_cases h : P.tail e = P.head e
  · obtain ⟨p,n,m,int⟩ := twoPartition _ (P.pos e)
    refine ⟨p,by simpa [h],?_,fun _ => int⟩
    intro i
    rcases m i with l|l|l <;> rw [l]
    · exact left
    · exact right
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
  obtain ⟨p,n,m⟩ := onePartition _ (P.pos e)
  refine ⟨p,by simpa [h],?_,fun eq => (h eq).elim⟩
  intro i
  rcases m i with l|l <;> rw [l]
  · exact left
  exact right

theorem splitRaw : ∃ C : Cells P.Point, C.verts = P.splitVertices ∧
    ∃ K : Pieces P.atlas C.toAtlas, ∀ e, (K.cuts e).n =
      if P.tail e = P.head e then 2 else 1 := by
  choose p hp using rawMarks P
  have gap (e : P.atlas.Edge) (j) (s) (hs : s ∈ Ioo ((p e).lo j) ((p e).hi j)) :
      (P.atlas.edge e).run s ∉ P.splitVertices := by
    have a := inner (p e) j hs
    intro h
    rcases Finset.mem_union.mp h with v|v
    · exact disjoint_left.mp (rawOff P e) ⟨_,a,rfl⟩ v
    obtain ⟨f,hf,q⟩ := Finset.mem_image.mp v
    have fmid : P.len f / 2 ∈ (P.atlas.edge f).interior := midInt _
    have eq : f = e := by_contra fun n =>
      disjoint_left.mp (rawDis P f e n) ⟨_,fmid,q⟩ ⟨_,a,rfl⟩
    subst f
    have es := rawInj P e fmid a q
    rcases (hp e).2.2 (Finset.mem_filter.mp hf).2 j with hi|lo
    · exact hs.2.ne (hi.trans es).symm
    exact hs.1.ne (lo.trans es)
  have each (e : P.atlas.Edge) (j) :
      InjOn (P.atlas.edge e).run (Icc ((p e).lo j) ((p e).hi j)) := by
    apply rawPart P e (I01.bounds (p e) j).1 (I01.bounds (p e) j).2.2
    intro eq
    rcases (hp e).2.2 eq j with q|q
    · exact .inr (q.trans_lt (half_lt_self (P.pos e)))
    exact .inl ((half_pos (P.pos e)).trans_eq q.symm)
  obtain ⟨C,v,K,k,_⟩ := splitCells P.atlas P.splitVertices p Finset.subset_union_left
    (rawConnected P) (rawCover P) (rawDis P) (rawInj P) (fun e => (hp e).2.1) gap each
  refine ⟨C,v,K,fun e => ?_⟩
  rw [k]
  exact (hp e).1

theorem installed (C : Cells X) : @Atlas.MetricByChains X C.toAtlas (chainMetric C) :=
  fun x y => ⟨linked C x y,glb (linked C) x y⟩

end Geo
open Geo

theorem realizePresentation :
  ∀ P : Presentation, ∃ d : MetricSpace P.Point,
    letI : MetricSpace P.Point := d
    (∀ x y, dist x y = P.atlas.chainDist x y) ∧
    P.atlas.MetricByChains ∧ P.atlas.LipTest ∧
    (∃ M : Model P.Point, M.verts = P.splitVertices ∧
      ∃ C : Pieces P.atlas M.toAtlas, ∀ e, (C.cuts e).n =
        if P.tail e = P.head e then 2 else 1) := by
  intro P
  obtain ⟨C,v,K,h⟩ := splitRaw P
  let _ := chainMetric C
  have L := linkedOf (rawConnected P) (rawCover P)
  have raw := (pieceMetric K L (linked C)).mpr (installed C)
  exact ⟨chainMetric C,fun x y => (raw x y).2.unique (glb L x y),raw,
    (characterize L).mp raw,⟨C,installed C⟩,v,K,h⟩

end TropicalRR
