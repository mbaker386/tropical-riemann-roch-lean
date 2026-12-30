module
public import TropicalRR.Phase05.Normal
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable {I : Type v} {M : Submodule T (X → T)}

theorem leTropicalSum (x : T) (A : Finset I) (u : I → T) :
    x ≤ ∑ i ∈ A, u i ↔ ∀ i ∈ A, x ≤ u i := by
  induction A using Finset.induction_on with
  | empty => simp [MinTropical.le_zero]
  | @insert i S h ih =>
    rw [Finset.sum_insert h]
    change x ≤ min (u i) (∑ j ∈ S, u j) ↔ _
    rw [le_min_iff,ih,Finset.forall_mem_insert]

theorem sumBelow (A : Finset I) (u : I → T) {i} (hi : i ∈ A) : ∑ j ∈ A, u j ≤ u i :=
  (leTropicalSum _ A u).mp le_rfl i hi

theorem weightOrder (a b : ℝ) (s : T) :
    scalar a ≤ scalar (-b) * s ↔ scalar (b+a) ≤ s := by
  rw [← multOrder (-b) (s := scalar (b+a)) (t := s),scalarProd,neg_add_cancel_left]

variable [Fintype I] (M : Submodule T (X → T)) (p : I → X) (a : I → ℝ)

def sampleForm : Dual M := ∑ i, scalar (-a i) • evaluation M (p i)

theorem sampleEval (s : M) : sampleForm M p a s = ∑ i, scalar (-a i) * s.val (p i) := by
  rw [sampleForm,LinearMap.sum_apply]
  rfl

theorem sampleThreshold (s : M) (b : ℝ) :
    scalar b ≤ sampleForm M p a s ↔ ∀ i, scalar (a i + b) ≤ s.val (p i) := by
  rw [sampleEval,leTropicalSum]
  simp only [Finset.mem_univ,forall_const,weightOrder]

theorem sampleAt (s : M) (v : X → ℝ) (e : s.val = tropicalize v) (i : I)
    (d : ∀ j, v (p i) - a i ≤ v (p j) - a j) :
    sampleForm M p a s = scalar (v (p i) - a i) := by
  apply le_antisymm
  · rw [sampleEval,e]
    refine (sumBelow _ _ (Finset.mem_univ i)).trans_eq ?_
    change scalar _ * scalar _ = _
    rw [scalarProd,add_comm,sub_eq_add_neg]
  rw [sampleThreshold,e]
  intro j
  apply scalarLe.mpr
  linarith [d j]

theorem sampleInSpan : ∃ c : Free X, extend (evaluation M) c = sampleForm M p a := by
  refine ⟨∑ i, Finsupp.single (p i) (scalar (-a i)),?_⟩
  rw [map_sum,sampleForm]
  exact Finset.sum_congr rfl fun i _ => Finsupp.linearCombination_single _ _ _

variable {M p a}

theorem finiteMinimum [Nonempty I] (f : I → ℝ) : ∃ i, ∀ j, f i ≤ f j := by
  obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨i,fun j => h j (Finset.mem_univ _)⟩

theorem sampleNonzero [Nonempty I] (p : I → X) (a : I → ℝ) {v : X → ℝ}
    (m : tropicalize v ∈ M) : sampleForm M p a ≠ 0 := by
  obtain ⟨i,w⟩ := finiteMinimum (fun j => v (p j) - a j)
  have e := sampleAt M p a ⟨_,m⟩ v rfl i w
  intro z
  rw [z,LinearMap.zero_apply] at e
  exact scalarNe _ e.symm

end TropicalRR.After026
