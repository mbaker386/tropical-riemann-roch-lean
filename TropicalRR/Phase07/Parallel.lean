module
public import TropicalRR.Phase07.Orientation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

def twoEdges : Presentation where
  nv := 2
  ne := 2
  nonempty := by decide
  tail _ := 0
  head _ := 1
  len _ := 1
  pos _ := zero_lt_one
  connected x y := by
    fin_cases x <;> fin_cases y
    · exact .refl
    · exact .single ⟨0,.inl ⟨rfl,rfl⟩⟩
    · exact .single ⟨0,.inr ⟨rfl,rfl⟩⟩
    · exact .refl

theorem parallelExample :
  ∃ (Y : Type) (_m : MetricSpace Y) (G : Model Y), UnitLength G ∧
    ∃ (v w : G.Vertex) (i j : G.Edge) (t : G.Height),
      v ≠ w ∧ i ≠ j ∧ Fintype.card G.Edge = 2 ∧
      (∀ e, G.start e = v ∧ G.finish e = w) ∧ Generic G t ∧
      (∀ x, ⌊t x⌋ = (-2 : ℤ)) ∧ (∀ x, t x < 0) ∧
      (∀ e, decide (Int.fract (t (G.start e)) < Int.fract (t (G.finish e))) = true) ∧
      nu G t v = 1 ∧ nu G t w = -1 := by
  have ne : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨m,G,_,u,V,E,_,_,ends⟩ := unitRealization twoEdges (fun _ => ne) (fun _ => rfl)
  let v := V (0 : Fin 2)
  let w := V (1 : Fin 2)
  have vw : v ≠ w := V.injective.ne ne
  have all (i : G.Edge) : G.start i = v ∧ G.finish i = w := by
    obtain ⟨j,rfl⟩ := E.surjective i
    exact ends j
  let r := fun _ : G.Edge => true
  have ac : (incidence G).Acyclic r := by
    apply alongArrow _ _ (fun x => if x = v then 0 else 1)
    rintro x y ⟨i,h⟩
    simp only [incidence,r,ite_true,(all i).1,(all i).2,Prod.mk.injEq] at h
    simp [← h.1,← h.2,vw.symm]
  obtain ⟨t,h,a,b,n⟩ := prescribedOrientation G u r (fun _ => -2) ac
  have c : Fintype.card G.Edge = 2 :=
    (Fintype.card_congr E).symm.trans (Fintype.card_fin 2)
  refine ⟨_,m,G,u,v,w,E (0 : Fin 2),E (1 : Fin 2),t,vw,E.injective.ne ne,c,all,h,a,?_,b,?_,?_⟩
  · intro x
    have q := Int.lt_floor_add_one (t x)
    rw [a] at q
    norm_num at q
    linarith
  · rw [n]
    simp [Incidence.indegree,r,Incidence.laplacian,incidence,fun i => (all i).1,c]
  rw [n]
  simp [Incidence.indegree,r,Incidence.laplacian,incidence,fun i => (all i).1,vw]

end TropicalRR.After044
