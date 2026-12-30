module
public import TropicalRR.Phase05.SeriesData
public import TropicalRR.Next.Rank

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X]

theorem freshPoint (g : IsMetricGraph X) (A : Finset X) {U : Set X}
    (o : IsOpen U) {x : X} (hx : x ∈ U) : ∃ y ∈ U, y ∉ A := by
  by_contra! bad
  have eq : U \ (↑(A.erase x) : Set X) = {x} := by
    ext y
    constructor
    · intro h
      exact (show y = x by
        by_contra ne
        exact h.2 (Finset.mem_erase.mpr ⟨ne,bad y h.1⟩))
    rintro rfl
    exact ⟨hx,Finset.notMem_erase _ _⟩
  exact noIsolated (Classical.choice g) x (eq ▸ o.sdiff (A.erase x).finite_toSet.isClosed)

theorem freshTuple {I : Type v} [Fintype I] (g : IsMetricGraph X) (A : Finset X)
    {V : Set (I → X)} (o : IsOpen V) (ne : V.Nonempty) :
    ∃ p : I ↪ X, (p : I → X) ∈ V ∧ ∀ i, p i ∉ A := by
  have step (s : Finset I) : ∃ p ∈ V, InjOn p (↑s : Set I) ∧ ∀ i ∈ s, p i ∉ A := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨p,h⟩ := ne
      exact ⟨p,h,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p,hp,h,a⟩ := ih
      have c : Continuous (fun y : X => Function.update p i y) := continuous_const.update i continuous_id
      have mem : p i ∈ (fun y => Function.update p i y) ⁻¹' V := by
        simpa using hp
      obtain ⟨y,hy,n⟩ := freshPoint g (A ∪ s.image p) (o.preimage c) mem
      have prev (j) (hj : j ∈ s) : Function.update p i y j = p j :=
        Function.update_of_ne (show j ≠ i from fun q => hi (q ▸ hj)) _ _
      have diff (j) (hj : j ∈ s) : y ≠ p j :=
        fun e => n (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,hj,e.symm⟩))
      refine ⟨Function.update p i y,hy,?_,?_⟩
      · intro j hj k hk e
        rcases Finset.mem_insert.mp hj with rfl|u <;> rcases Finset.mem_insert.mp hk with rfl|v
        · rfl
        · rw [Function.update_self,prev _ v] at e
          exact (diff _ v e).elim
        · rw [Function.update_self,prev _ u] at e
          exact (diff _ u e.symm).elim
        rw [prev _ u,prev _ v] at e
        exact h u v e
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|v
      · rw [Function.update_self]
        exact fun b => n (Finset.mem_union_left _ b)
      rw [prev _ v]
      exact a _ v
  obtain ⟨p,h,i,n⟩ := step Finset.univ
  rw [Finset.coe_univ,injOn_univ] at i
  exact ⟨⟨p,i⟩,h,fun j => n j (Finset.mem_univ _)⟩

end TropicalRR.After026
