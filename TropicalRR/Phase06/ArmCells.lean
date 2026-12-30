module
public import TropicalRR.Phase06.Retain

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {D : Divisor X} (S : Star D) {M : Model X}

def collapse (x : X) := if stays S x then x else S.center

theorem onCollapsedArm {i : Fin S.n} {x : X} (m : x ∈ (S.arm i).closedArc) :
    collapse S x = S.center ∨ collapse S x = (S.arm i).dst := by
  unfold collapse
  split
  next h =>
    exact (diffEnds m (h i)).imp (fun a => a.trans (S.directions.1 i).2) id
  exact Or.inl rfl

theorem joinReplacement (a : S.center ∈ M.verts) (v : ∀ i, (S.arm i).dst ∈ M.verts)
    (A : Atlas X) (z : A.verts = M.verts.filter (stays S))
    (f : newIndex S M ≃ A.Edge) (h : ∀ j, A.edge (f j) = chosenEdge S M j) :
    A.Connected := by
  have oldStep (e : M.Edge) :
      Relation.ReflTransGen A.Adj (collapse S (M.edge e).src) (collapse S (M.edge e).dst) := by
    by_cases k : keep S M e
    · have l := keptOutside S k (show (M.edge e).src ∈ _ from ⟨_,zeroDom _,rfl⟩)
      have r := keptOutside S k (show (M.edge e).dst ∈ _ from ⟨_,lenDom _,rfl⟩)
      rw [collapse,ite_eq_left l,collapse,ite_eq_left r]
      exact .single ⟨f (.inr ⟨e,k⟩),by rw [h]; exact .inl ⟨rfl,rfl⟩⟩
    obtain ⟨i,_,sub⟩ := onArm S a v k
    have w : Relation.ReflTransGen A.Adj S.center (S.arm i).dst :=
      .single ⟨f (.inl i),by rw [h]; exact .inl ⟨(S.directions.1 i).2,rfl⟩⟩
    have l := onCollapsedArm S (sub (show (M.edge e).src ∈ _ from ⟨_,zeroDom _,rfl⟩))
    have r := onCollapsedArm S (sub (show (M.edge e).dst ∈ _ from ⟨_,lenDom _,rfl⟩))
    rcases l with l|l <;> rcases r with r|r <;> rw [l,r] <;>
      first | exact w | exact pathReverse w
  have walk {x y} (u : Relation.ReflTransGen M.Adj x y) :
      Relation.ReflTransGen A.Adj (collapse S x) (collapse S y) := by
    induction u with
    | refl => exact .refl
    | tail _ t ih =>
      obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := t
      · exact ih.trans (oldStep e)
      exact ih.trans (pathReverse (oldStep e))
  intro x hx y hy
  rw [z,Finset.mem_filter] at hx hy
  simpa only [collapse,ite_eq_left hx.2,ite_eq_left hy.2] using walk (M.connected x hx.1 y hy.1)

theorem chosenCover (a : S.center ∈ M.verts) (v : ∀ i, (S.arm i).dst ∈ M.verts)
    {x : X} (q : x ∉ M.verts.filter (stays S)) :
    ∃ j, x ∈ (chosenEdge S M j).openArc := by
  by_cases o : stays S x
  · obtain ⟨e,h⟩ := M.cover x (fun m => q (Finset.mem_filter.mpr ⟨m,o⟩))
    by_cases k : keep S M e
    · exact ⟨.inr ⟨e,k⟩,h⟩
    obtain ⟨i,m,_⟩ := onArm S a v k
    exact (o i (m h)).elim
  obtain ⟨i,h⟩ := not_forall.mp o
  exact ⟨.inl i,not_not.mp h⟩

theorem chosenOff (M : Model X) (i : newIndex S M) :
    Disjoint (chosenEdge S M i).openArc (↑(M.verts.filter (stays S)) : Set X) := by
  apply disjoint_left.mpr
  intro x h q
  obtain ⟨m,k⟩ := Finset.mem_filter.mp q
  rcases i with i|i
  · exact k i h
  exact offArc M _ h m

theorem armCells (a : S.center ∈ M.verts) (v : ∀ i, (S.arm i).dst ∈ M.verts) :
    ∃ C : Cells X, C.verts = M.verts.filter (stays S) ∧
      ∃ f : newIndex S M ≃ C.Edge, ∀ j, C.edge (f j) = chosenEdge S M j := by
  let p := Fintype.equivFin (newIndex S M)
  let A : Atlas X := {
    verts := M.verts.filter (stays S)
    size := Fintype.card (newIndex S M)
    nonempty := Fintype.card_pos_iff.mpr ⟨.inl ⟨0,S.pos⟩⟩
    edge i := chosenEdge S M (p.symm i)
    left_mem i := Finset.mem_filter.mpr (chosenEnds S a v _).1
    right_mem i := Finset.mem_filter.mpr (chosenEnds S a v _).2 }
  have h (j) : A.edge (p j) = chosenEdge S M j :=
    congrArg (chosenEdge S M) (p.symm_apply_apply j)
  let C : Cells X := {
    toAtlas := A
    inj i := (chosenSegment S M (p.symm i)).1
    off i := chosenOff S M (p.symm i)
    disjoint i j n := chosenDisjoint S M (p.symm.injective.ne n)
    cover := by
      intro x hx
      obtain ⟨j,q⟩ := chosenCover S a v hx
      exact ⟨p j,by rw [h]; exact q⟩
    connected := joinReplacement S a v A rfl p h }
  exact ⟨C,rfl,p,h⟩

end TropicalRR.After036
