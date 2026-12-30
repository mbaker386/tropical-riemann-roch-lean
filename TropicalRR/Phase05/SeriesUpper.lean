module
public import TropicalRR.Phase05.FamilyMin
public import TropicalRR.Phase05.Samples
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable {k : ℕ} {M : Submodule T (X → T)}

def strictSize (M : Submodule T (X → T)) (k : ℕ) :=
  0 < k ∧ ∃ f : Fin k → X → ℝ, (∀ i, tropicalize (f i) ∈ M) ∧ strictFamily f

theorem rankBound {f : Fin k → X → ℝ} (m : ∀ i, tropicalize (f i) ∈ M)
    (h : independent f) : (k : ℕ∞) ≤ independenceRank M :=
  le_sSup ⟨k,f,m,h,rfl⟩

theorem strictBound (h : strictSize M k) : (k : ℕ∞) ≤ independenceRank M := by
  obtain ⟨pos,f,m,w⟩ := h
  let _ : Nonempty (Fin k) := ⟨⟨0,pos⟩⟩
  exact rankBound m (strictIndependent w)

theorem largerFamily [Nonempty (Fin k)] {f : Fin k → X → ℝ} (m : ∀ i, tropicalize (f i) ∈ M)
    (p : Fin k ↪ X) (w : ∀ i j, i ≠ j → f i (p i) < f j (p i))
    {v : X → ℝ} (n : tropicalize v ∈ M) (b : ∀ i, envelope f (p i) ≤ v (p i))
    {x : X} (gap : v x < envelope f x) : strictSize M (k+1) := by
  obtain ⟨t,lo,hi⟩ := exists_between gap
  let a := t - v x
  let u : Fin (k+1) → X → ℝ := Fin.cons (α := fun _ => X → ℝ) (fun y => v y + a) f
  have z (y) : u 0 y = v y + a := rfl
  have s (i : Fin k) : u i.succ = f i := Fin.cons_succ _ _ _
  refine ⟨by omega,u,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact plusMem n a
    | succ j => rw [s]; exact m j
  intro i
  cases i using Fin.cases with
  | zero =>
    refine ⟨x,fun j h => ?_⟩
    cases j using Fin.cases with
    | zero => exact (h rfl).elim
    | succ j =>
      rw [z,s]
      have l : envelope f x ≤ f j x := minBelow _ j
      dsimp [a]
      linarith
  | succ i =>
    refine ⟨p i,fun j h => ?_⟩
    rw [s]
    cases j using Fin.cases with
    | zero =>
      rw [z,← envelopeAt (w i)]
      exact (b i).trans_lt (lt_add_of_pos_right _ (sub_pos.mpr lo))
    | succ j =>
      rw [s]
      exact w i j (fun e => h (congrArg Fin.succ e))

variable [MetricSpace X] {D : Divisor X}

theorem maximalSample (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (h : strictSize M k) (maximal : ¬strictSize M (k+1)) :
    SampleSize (M : Set (X → T)) k := by
  obtain ⟨pos,f,m,w⟩ := h
  let _ : Nonempty (Fin k) := ⟨⟨0,pos⟩⟩
  refine ⟨pos,_,envelopeMem m,tropNe g _,fun _ => scalarNe _,fun A => ?_⟩
  obtain ⟨p,r,l⟩ := strictPoints g sub m w A
  refine ⟨p,l,?_⟩
  intro s ms b x
  rcases sub ms with z|⟨v,_,rfl⟩
  · rw [z]
    exact le_top
  apply scalarLe.mpr
  by_contra! e
  exact maximal (largerFamily m p r ms (fun i => scalarLe.mp (b i)) e)

theorem seriesUpper (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D) (n : M ≠ ⊥) :
    evaluationDimension (M : Set (X → T)) ≤ independenceRank M := by
  by_cases a : independenceRank M = ⊤
  · rw [a]; exact le_top
  let S := {k | strictSize M k}
  have bd : BddAbove S := by
    refine ⟨(independenceRank M).toNat,fun k h => ?_⟩
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat a]
    exact strictBound h
  have sn : S.Nonempty := by
    obtain ⟨f,_,m⟩ := subWitness sub n
    obtain ⟨x⟩ := graphPoint g
    exact ⟨1,zero_lt_one,fun _ => f.val,fun _ => m,fun i => ⟨x,fun j h =>
      (h (Subsingleton.elim i j)).elim⟩⟩
  have t : strictSize M (sSup S) := Nat.sSup_mem sn bd
  have z : ¬ strictSize M (sSup S+1) := fun h => Nat.not_succ_le_self _ (le_csSup bd h)
  exact (sampleBound (maximalSample g sub t z)).trans (strictBound t)

end TropicalRR.After026
