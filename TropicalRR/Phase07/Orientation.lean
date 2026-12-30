module
public import TropicalRR.Phase07.Order

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {M : Model X} {t : M.Height}

theorem unitNu (u : UnitLength M) (h : Generic M t) (v : M.Vertex) :
    nu M t v = (incidence M).indegree (reverseAt M t) v - 1 -
      (incidence M).laplacian (fun x => ⌊t x⌋) v := by
  rw [nu,sub_right_comm _ 1,sub_left_inj,ceilingSum,Incidence.indegree,
    Incidence.laplacian,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [slope,u i,div_one,neg_sub,ceilDifference,incidence,reverseAt]
  rcases lt_or_gt_of_ne ((genericOnUnits u).mp h i) with l|l
  · simp only [l,l.not_gt,ite_true,ite_false,decide_true]
    by_cases a : M.start i = v <;> by_cases b : M.finish i = v <;> simp [a,b]
    omega
  simp only [l,l.not_gt,ite_true,ite_false,decide_false,Bool.false_eq_true]
  by_cases a : M.start i = v <;> by_cases b : M.finish i = v <;> simp [a,b]
  omega

theorem unitTransfer :
  ∀ {Y : Type u} [MetricSpace Y] (G : Model Y), UnitLength G → ∀ A : G.Vertex → ℤ,
    ((incidence G).discreteEmpty A ↔ EmptySystem (liftVertices G A)) ∧
    (∀ t : G.Height, Generic G t →
      let r := fun e => decide (Int.fract (t (G.start e)) < Int.fract (t (G.finish e)))
      (incidence G).Acyclic r ∧
        ∀ v, nu G t v = (incidence G).indegree r v - 1 -
          (incidence G).laplacian (fun w => ⌊t w⌋) v) := by
  intro Y _ G u A
  exact ⟨unitEmpty G u A,fun _ h => ⟨downhill u h,unitNu u h⟩⟩

theorem prescribedOrientation :
  ∀ {Y : Type u} [MetricSpace Y] (G : Model Y), UnitLength G →
    ∀ (r : G.Edge → Bool) (a : G.Vertex → ℤ), (incidence G).Acyclic r →
      ∃ t : G.Height, Generic G t ∧ (∀ v, ⌊t v⌋ = a v) ∧
        (∀ e, decide (Int.fract (t (G.start e)) < Int.fract (t (G.finish e))) = r e) ∧
        (∀ v, nu G t v = (incidence G).indegree r v - 1 - (incidence G).laplacian a v) := by
  intro Y _ G u r a k
  obtain ⟨b,range,strict⟩ := compatibleFraction k
  let t : G.Height := fun x => (a x:ℝ) + b x
  have floor (x : G.Vertex) : ⌊t x⌋ = a x := by
    unfold t
    rw [Int.floor_intCast_add,Int.floor_eq_zero_iff.mpr (range x),add_zero]
  have part (x : G.Vertex) : Int.fract (t x) = b x :=
    (Int.fract_intCast_add _ _).trans (Int.fract_eq_self.mpr (range x))
  have order (i : G.Edge) : Int.fract (t (G.start i)) ≠ Int.fract (t (G.finish i)) ∧
      reverseAt G t i = r i := by
    rw [reverseAt,part,part]
    cases e : r i
    · have l := strict (G.start i) (G.finish i) ⟨i,by simp [incidence,e]⟩
      exact ⟨l.ne',decide_eq_false l.not_gt⟩
    have l := strict (G.finish i) (G.start i) ⟨i,by simp [incidence,e]⟩
    exact ⟨l.ne,decide_eq_true l⟩
  have generic : Generic G t := (genericOnUnits u).mpr (fun i => (order i).1)
  refine ⟨t,generic,floor,fun i => (order i).2,fun v => ?_⟩
  rw [unitNu u generic,show reverseAt G t = r from funext fun i => (order i).2,
    show (fun x => ⌊t x⌋) = a from funext floor]

theorem genericNu_iff_orientation :
  ∀ {Y : Type u} [MetricSpace Y] (G : Model Y), UnitLength G → ∀ A : G.Vertex → ℤ,
    (∃ t : G.Height, Generic G t ∧ nu G t = A) ↔
      ∃ (r : G.Edge → Bool) (z : G.Vertex → ℤ), (incidence G).Acyclic r ∧
        ∀ v, A v = (incidence G).indegree r v - 1 - (incidence G).laplacian z v := by
  intro Y _ G u A
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨reverseAt G t,_,downhill u h,unitNu u h⟩
  rintro ⟨r,a,k,d⟩
  obtain ⟨t,h,_,_,e⟩ := prescribedOrientation G u r a k
  exact ⟨t,h,funext fun v => (e v).trans (d v).symm⟩

end TropicalRR.After044
