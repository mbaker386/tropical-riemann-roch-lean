module
public import TropicalRR.Next.Signed
public import TropicalRR.Next.Variation

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {M N : Model X} (C : CutData M N)

/-- Number of strictly internal marks of an old edge. -/
def innerCount (e : M.Edge) := (C.cuts e).n - 1

theorem pieceCount (e : M.Edge) : innerCount C e + 1 = (C.cuts e).n :=
  Nat.sub_add_cancel (C.cuts e).pos

def slot (e : M.Edge) : Fin (innerCount C e + 1) ≃ Fin (C.cuts e).n :=
  finCongr (pieceCount C e)

def indexOf (e : M.Edge) (j : Fin (innerCount C e + 1)) : N.Edge :=
  C.index ⟨e,slot C e j⟩

def backward (e : M.Edge) (j : Fin (innerCount C e + 1)) : Bool :=
  C.rev e (slot C e j)

def position (e : M.Edge) (i : Fin (innerCount C e + 2)) : ℝ :=
  (C.cuts e).x (Fin.cast (congrArg Nat.succ (pieceCount C e)) i)

theorem firstPos (e : M.Edge) : position C e 0 = 0 := by
  unfold position
  rw [show Fin.cast (congrArg Nat.succ (pieceCount C e)) 0 = 0 from Fin.ext rfl]
  exact (C.cuts e).first

theorem lastPos (e : M.Edge) :
    position C e (Fin.last (innerCount C e + 1)) = (M.edge e).len := by
  unfold position
  rw [show Fin.cast (congrArg Nat.succ (pieceCount C e)) (Fin.last (innerCount C e + 1)) =
      Fin.last (C.cuts e).n from Fin.ext (pieceCount C e)]
  exact (C.cuts e).last

theorem posStrict (e : M.Edge) : StrictMono (position C e) :=
  fun _ _ h => (C.cuts e).strict h

theorem posDom (e : M.Edge) (i : Fin (innerCount C e + 2)) :
    position C e i ∈ (M.edge e).dom :=
  ⟨(firstPos C e).symm.trans_le ((posStrict C e).monotone (Fin.zero_le _)),
    ((posStrict C e).monotone (Fin.le_last _)).trans_eq (lastPos C e)⟩

theorem markLeft (e : M.Edge) (j : Fin (innerCount C e + 1)) :
    ((N.edge (indexOf C e j)).orient (backward C e j)).src =
      (M.edge e).run (position C e j.castSucc) := subStart C e (slot C e j)

theorem markRight (e : M.Edge) (j : Fin (innerCount C e + 1)) :
    ((N.edge (indexOf C e j)).orient (backward C e j)).dst =
      (M.edge e).run (position C e j.succ) := subFinish C e (slot C e j)

theorem markMem (e : M.Edge) (i : Fin (innerCount C e + 2)) :
    (M.edge e).run (position C e i) ∈ N.verts := by
  cases i using Fin.cases with
  | zero =>
    rw [firstPos]
    exact C.keeps (M.left_mem e)
  | succ j =>
    rw [← markRight]
    cases backward C e j
    · exact N.right_mem _
    simp only [Chart.orient,ite_true,flipDst]
    exact N.left_mem _

def node (e : M.Edge) (i : Fin (innerCount C e + 2)) : N.Vertex :=
  ⟨_,markMem C e i⟩

def oldNode (x : M.Vertex) : N.Vertex := ⟨x.val,C.keeps x.property⟩

theorem nodeFirst (e : M.Edge) : node C e 0 = oldNode C (M.start e) := by
  apply Subtype.ext
  change (M.edge e).run (position C e 0) = _
  rw [firstPos]
  rfl

theorem nodeLast (e : M.Edge) :
    node C e (Fin.last (innerCount C e + 1)) = oldNode C (M.finish e) := by
  apply Subtype.ext
  change (M.edge e).run (position C e _) = _
  rw [lastPos]
  rfl

theorem fineEnds (e : M.Edge) (j : Fin (innerCount C e + 1)) :
    (backward C e j = false ∧ N.start (indexOf C e j) = node C e j.castSucc ∧
      N.finish (indexOf C e j) = node C e j.succ) ∨
    (backward C e j = true ∧ N.start (indexOf C e j) = node C e j.succ ∧
      N.finish (indexOf C e j) = node C e j.castSucc) := by
  have l := markLeft C e j
  have r := markRight C e j
  cases h : backward C e j
  · rw [h] at l r
    exact .inl ⟨rfl,Subtype.ext l,Subtype.ext r⟩
  rw [h] at l r
  simp only [Chart.orient,ite_true,flipSrc,flipDst] at l r
  exact .inr ⟨rfl,Subtype.ext r,Subtype.ext l⟩

def cutNode (e : M.Edge) (i : Fin (innerCount C e)) : N.Vertex := node C e i.castSucc.succ

theorem jointOpen (e : M.Edge) (i : Fin (innerCount C e)) :
    (cutNode C e i).val ∈ (M.edge e).openArc := by
  refine ⟨position C e i.castSucc.succ,⟨?_,?_⟩,rfl⟩
  · rw [← firstPos C e]
    exact posStrict C e (Fin.succ_pos _)
  rw [← lastPos C e]
  exact posStrict C e (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last i))

theorem eachFine (k : N.Edge) : ∃ e j, indexOf C e j = k := by
  obtain ⟨⟨e,i⟩,rfl⟩ := C.index.surjective k
  obtain ⟨j,rfl⟩ := (slot C e).surjective i
  exact ⟨e,j,rfl⟩

theorem sumFine {A : Type v} [AddCommMonoid A] (f : N.Edge → A) :
    (∑ k, f k) = ∑ e, ∑ j, f (indexOf C e j) := by
  rw [sumPieces M C]
  apply Finset.sum_congr rfl
  intro e _
  exact (Equiv.sum_comp (slot C e) (fun j => f (C.index ⟨e,j⟩))).symm

end TropicalRR.Next
