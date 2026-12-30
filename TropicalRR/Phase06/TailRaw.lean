module
public import TropicalRR.Phase06.LoopLength
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo Presentation

theorem rawTail (P : Presentation) (i j : Fin P.ne) (ne : i ≠ j)
    (edges : ∀ k : Fin P.ne, k = i ∨ k = j)
    (verts : ∀ k : Fin P.nv, k = P.tail i ∨ k = P.head i)
    (d : P.tail i ≠ P.head i) (b : P.tail j = P.head i) (u : P.head j = P.head i) :
    TailShape (P.atlas.edge i) (P.atlas.edge j) := by
  let a := P.atlas.edge i
  let l := P.atlas.edge j
  have p : a.src = Point.vertex (P.tail i) := rawZero P i
  have q : a.dst = Point.vertex (P.head i) := rawLen P i
  have f : l.src = a.dst := (rawZero P j).trans ((congrArg Point.vertex b).trans q.symm)
  have g : l.dst = a.dst := (rawLen P j).trans ((congrArg Point.vertex u).trans q.symm)
  refine ⟨rawPart P i le_rfl le_rfl (fun h => (d h).elim),f,g,?_,?_,?_⟩
  · intro x hx y hy e
    have m : max x y < P.len j := max_lt hx.2 hy.2
    exact rawPart P j le_rfl m.le (fun _ => .inr m)
      ⟨hx.1,le_max_left _ _⟩ ⟨hy.1,le_max_right _ _⟩ e
  · ext x
    constructor
    · rintro ⟨w,z⟩
      by_cases m : x ∈ l.openArc
      · exfalso
        by_cases n : x ∈ a.openArc
        · exact disjoint_left.mp (rawDis P i j ne) n m
        have v : x ∈ P.atlas.verts := (diffEnds w n).elim
          (fun r => r.symm ▸ P.atlas.left_mem i) (fun r => r.symm ▸ P.atlas.right_mem i)
        exact disjoint_left.mp (rawOff P j) m v
      exact (diffEnds z m).elim (fun t => t.trans f) (fun t => t.trans g)
    rintro rfl
    exact ⟨⟨_,lenDom _,rfl⟩,⟨_,zeroDom _,f⟩⟩
  apply eq_univ_of_forall
  intro x
  by_cases m : x ∈ P.atlas.verts
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp m
    left
    rcases verts k with rfl|rfl
    · exact ⟨_,zeroDom _,p⟩
    exact ⟨_,lenDom _,q⟩
  obtain ⟨k,w⟩ := rawCover P x m
  rcases edges k with rfl|rfl
  · exact .inl (openInClosed _ w)
  exact .inr (openInClosed _ w)

def tailPresentation : Presentation where
  nv := 2
  ne := 2
  nonempty := by decide
  tail := id
  head := fun _ => 1
  len := fun _ => 1
  pos := fun _ => zero_lt_one
  connected := by
    intro x y
    fin_cases x <;> fin_cases y
    · exact .refl
    · exact .single ⟨0,.inl ⟨rfl,rfl⟩⟩
    · exact .single ⟨0,.inr ⟨rfl,rfl⟩⟩
    exact .refl

theorem concreteTail :
    ∃ (W : Type) (_m : MetricSpace W), IsMetricGraph W ∧ ∃ a l : Chart W, TailAndCircle a l := by
  let P := tailPresentation
  have h := rawTail P (0 : Fin 2) (1 : Fin 2) (by change (0 : Fin 2) ≠ 1; decide)
    (by change ∀ k : Fin 2, k = 0 ∨ k = 1; decide)
    (by change ∀ k : Fin 2, k = 0 ∨ k = 1; decide)
    (by change (0 : Fin 2) ≠ 1; decide) rfl rfl
  obtain ⟨m,g,p⟩ := installTail h rfl
  exact ⟨P.Point,m,g,_,_,p⟩

end TropicalRR.After036
