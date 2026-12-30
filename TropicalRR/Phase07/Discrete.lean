module
public import TropicalRR.Next.Defect
public import TropicalRR.Proofs.Geometry.Present

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable {V : Type u} {E : Type v} [Fintype E] [Fintype V]

theorem lapTotal (G : Incidence V E) (a : V → ℤ) :
    (∑ v, G.laplacian a v) = 0 := by
  unfold Incidence.laplacian
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_add_distrib]
  simp [eq_comm]

theorem noSectionNeg (G : Incidence V E) (A : V → ℤ) (h : (∑ v, A v) < 0) :
    G.discreteEmpty A := by
  rintro ⟨a, ha⟩
  have k := Finset.sum_nonneg (s := Finset.univ) (fun v _ => ha v)
  rw [Finset.sum_add_distrib,lapTotal,add_zero] at k
  exact h.not_ge k

theorem discreteMinimum :
  ∀ {Y : Type u} [MetricSpace Y] (G : Model Y) (A : G.Vertex → ℤ),
    ∃ B : G.Vertex → ℤ, (incidence G).discreteTest A B ∧
      (∑ v, B v) = (incidence G).discreteRank A + 1 ∧
      ∀ C : G.Vertex → ℤ, (incidence G).discreteTest A C → (∑ v, B v) ≤ ∑ v, C v := by
  intro Y _ G A
  let I := incidence G
  let x := G.start ⟨0,G.nonempty⟩
  let n := (∑ v, A v).toNat + 1
  let E := fun v => if x = v then (n : ℤ) else 0
  have pos : 0 ≤ E := by
    intro v
    change 0 ≤ if x = v then (n : ℤ) else 0
    split <;> omega
  have total : (∑ v, E v) = n := by simp [E]
  have test : I.discreteTest A E := by
    refine ⟨pos,noSectionNeg _ _ ?_⟩
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,total]
    unfold n
    omega
  let S := {k : ℕ | ∃ B, I.discreteTest A B ∧ (∑ v, B v) = (k : ℤ)}
  have ne : S.Nonempty := ⟨n,E,test,total⟩
  obtain ⟨B,h,d⟩ := Nat.sInf_mem ne
  refine ⟨B,h,?_,?_⟩
  · exact d.trans (sub_add_cancel _ 1).symm
  intro C c
  have hn : 0 ≤ ∑ v, C v := Finset.sum_nonneg (fun v _ => c.1 v)
  have hi : sInf S ≤ (∑ v, C v).toNat :=
    Nat.sInf_le (s := S) (show _ ∈ S from ⟨C,c,by omega⟩)
  omega

theorem discreteBoundary :
  ∀ {Y : Type u} [MetricSpace Y] (G : Model Y) (A : G.Vertex → ℤ),
    ((∑ v, A v) < 0 → (incidence G).discreteEmpty A) ∧
    ((incidence G).discreteEmpty A ↔ (incidence G).discreteTest A 0) ∧
    ((incidence G).discreteEmpty A ↔ (incidence G).discreteRank A = -1) := by
  intro Y _ G A
  obtain ⟨B,t,d,m⟩ := discreteMinimum G A
  have z : (incidence G).discreteEmpty A ↔ (incidence G).discreteTest A 0 := by
    simp [Incidence.discreteTest]
  refine ⟨noSectionNeg _ _,z,?_⟩
  constructor
  · intro h
    have l := m 0 (z.mp h)
    simp only [Pi.zero_apply,Finset.sum_const_zero] at l
    have hn : 0 ≤ ∑ v, B v := Finset.sum_nonneg (fun v _ => t.1 v)
    omega
  intro h
  have b0 : B = 0 := by
    funext v
    have k := Finset.single_le_sum (f := B) (fun x _ => t.1 x) (Finset.mem_univ v)
    exact le_antisymm (show B v ≤ 0 by omega) (t.1 v)
  exact z.mpr (b0 ▸ t)

theorem unitRealization :
  ∀ P : Presentation, (∀ e, P.tail e ≠ P.head e) → (∀ e, P.len e = 1) →
    ∃ (_m : MetricSpace P.Point) (M : Model P.Point),
      M.toAtlas = P.atlas ∧ UnitLength M ∧
      ∃ (v : Fin P.nv ≃ M.Vertex) (e : Fin P.ne ≃ M.Edge),
        (∀ i, (v i).val = Presentation.Point.vertex i) ∧
        (∀ i, M.edge (e i) = P.atlas.edge i) ∧
        (∀ i, M.start (e i) = v (P.tail i) ∧ M.finish (e i) = v (P.head i)) := by
  intro P l u
  let C := Geo.rawCells P l
  let _ := Geo.chainMetric C
  let M : Model P.Point := ⟨C,Geo.installed C⟩
  exact ⟨inferInstance,M,rfl,u,Geo.rawNumber P,Equiv.refl _,Geo.rawNumVal P,
    fun _ => rfl,fun i => ⟨Subtype.ext (Geo.rawZero P i),Subtype.ext (Geo.rawLen P i)⟩⟩

end TropicalRR.After044
