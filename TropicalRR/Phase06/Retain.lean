module
public import TropicalRR.Phase06.Subarc
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {D : Divisor X} (S : Star D) {M : Model X}

def stays (x : X) := ∀ i, x ∉ (S.arm i).openArc
def keep (M : Model X) (e : M.Edge) := ∀ i, Disjoint (M.edge e).openArc (S.arm i).openArc

theorem centerStays : stays S S.center := by
  rintro i ⟨t,ht,e⟩
  exact ht.1.ne ((S.directions.1 i).1.1 (zeroDom _) (Ioo_subset_Icc_self ht)
    ((S.directions.1 i).2.trans e.symm))

theorem tipNe (i : Fin S.n) : (S.arm i).dst ≠ S.center := by
  intro h
  exact (S.arm i).pos.ne ((S.directions.1 i).1.1 (zeroDom _) (lenDom _)
    ((S.directions.1 i).2.trans h.symm))

theorem tipStays (i : Fin S.n) : stays S (S.arm i).dst := by
  intro j h
  by_cases n : i = j
  · subst j
    obtain ⟨t,ht,e⟩ := h
    exact ht.2.ne ((S.directions.1 i).1.1 (Ioo_subset_Icc_self ht) (lenDom _) e)
  exact tipNe S i (S.meet i j n ⟨⟨_,lenDom _,rfl⟩,openInClosed _ h⟩)

theorem tipsInj : Function.Injective (fun i => (S.arm i).dst) := by
  intro i j h
  by_contra n
  exact tipNe S i (S.meet i j n ⟨⟨_,lenDom _,rfl⟩,⟨_,lenDom _,h.symm⟩⟩)

theorem sideOpen (g : IsMetricGraph X) (i : Fin S.n) : IsOpen (S.arm i).openArc :=
  clearOpen g (S.directions.1 i).1 (fun y h => (S.clear i y h).1)

theorem keptOutside {e : M.Edge} (k : keep S M e) {x : X} (a : x ∈ (M.edge e).closedArc) :
    stays S x := fun i => disjoint_left.mp (retainedOff (M := M) (sideOpen S ⟨M⟩ i) (k i)) a

theorem incidentRemoved (i : M.EndAt S.center) : ¬keep S M i.val.1 := by
  intro k
  obtain ⟨j,r,p,u,v,e⟩ := S.directions.2.2 _ (armSegment i) i.property
  have z := half_pos p
  have a : (arm M i).run (r/2) ∈ (M.edge i.val.1).openArc :=
    orientedInside _ _ ⟨_,⟨z,(half_lt_self p).trans_le u⟩,rfl⟩
  exact disjoint_left.mp (k j) a ⟨_,⟨z,(half_lt_self p).trans_le v⟩,
    (e _ ⟨z.le,(half_lt_self p).le⟩).symm⟩

theorem noKeptCenter {e : M.Edge} (k : keep S M e) :
    S.center ∉ ({(M.edge e).src,(M.edge e).dst} : Set X) := by
  rw [mem_insert_iff,mem_singleton_iff]
  rintro (h|h)
  · exact incidentRemoved S (M := M) ⟨(e,false),h.symm⟩ k
  exact incidentRemoved S (M := M) ⟨(e,true),(flipSrc _).trans h.symm⟩ k

theorem onArm (a : S.center ∈ M.verts) (v : ∀ i, (S.arm i).dst ∈ M.verts)
    {e : M.Edge} (n : ¬ keep S M e) :
    ∃ i, (M.edge e).openArc ⊆ (S.arm i).openArc ∧
      (M.edge e).closedArc ⊆ (S.arm i).closedArc := by
  unfold keep at n
  obtain ⟨i,n⟩ := not_forall.mp n
  obtain ⟨x,y,z⟩ := Set.not_disjoint_iff.mp n
  exact ⟨i,armPiece M e (S.directions.1 i).1 (sideOpen S ⟨M⟩ i)
    ((S.directions.1 i).2.symm ▸ a) (v i) ⟨x,y,z⟩⟩

abbrev newIndex (M : Model X) := Fin S.n ⊕ {e : M.Edge // keep S M e}

def chosenEdge (M : Model X) : newIndex S M → Chart X :=
  Sum.elim S.arm (fun e => M.edge e.val)

theorem chosenSegment (M : Model X) (j : newIndex S M) : Segment (chosenEdge S M j) := by
  rcases j with i|k
  · exact (S.directions.1 i).1
  exact edgeSegment M k.val

theorem chosenEnds (a : S.center ∈ M.verts) (v : ∀ i, (S.arm i).dst ∈ M.verts)
    (j : newIndex S M) :
    ((chosenEdge S M j).src ∈ M.verts ∧ stays S (chosenEdge S M j).src) ∧
    ((chosenEdge S M j).dst ∈ M.verts ∧ stays S (chosenEdge S M j).dst) := by
  rcases j with i|k
  · exact ⟨(S.directions.1 i).2.symm ▸ (show S.center ∈ M.verts ∧ stays S S.center from
      ⟨a,centerStays S⟩),v i,tipStays S i⟩
  exact ⟨⟨M.left_mem _,keptOutside S k.property ⟨_,zeroDom _,rfl⟩⟩,
    M.right_mem _,keptOutside S k.property ⟨_,lenDom _,rfl⟩⟩

theorem chosenDisjoint (M : Model X) {i j : newIndex S M} (h : i ≠ j) :
    Disjoint (chosenEdge S M i).openArc (chosenEdge S M j).openArc := by
  rcases i with i|i <;> rcases j with j|j
  · apply disjoint_left.mpr
    intro x l r
    have e : x = S.center := S.meet i j (fun w => h (congrArg Sum.inl w))
      ⟨openInClosed _ l,openInClosed _ r⟩
    exact centerStays S i (e ▸ l)
  · exact (j.property i).symm
  · exact i.property j
  exact M.disjoint _ _ (fun e => h (congrArg Sum.inr (Subtype.ext e)))

theorem chosenSimple (s : M.Simple) :
    Function.Injective (fun j : newIndex S M =>
      ({(chosenEdge S M j).src,(chosenEdge S M j).dst} : Set X)) := by
  have c (i : Fin S.n) : S.center ∈ ({(S.arm i).src,(S.arm i).dst} : Set X) :=
    mem_insert_iff.mpr (.inl (S.directions.1 i).2.symm)
  intro i j e
  rcases i with i|i <;> rcases j with j|j
  · change ({(S.arm i).src,(S.arm i).dst} : Set X) = {(S.arm j).src,(S.arm j).dst} at e
    have b : (S.arm i).dst ∈ ({(S.arm j).src,(S.arm j).dst} : Set X) := by rw [← e]; simp
    apply congrArg Sum.inl
    apply tipsInj S
    exact mem_singleton_iff.mp ((mem_insert_iff.mp b).resolve_left (fun q =>
      tipNe S i (q.trans (S.directions.1 j).2)))
  · exact (noKeptCenter S j.property (e.subset (c i))).elim
  · exact (noKeptCenter S i.property (e.symm.subset (c j))).elim
  exact congrArg Sum.inr (Subtype.ext (s e))

end TropicalRR.After036
