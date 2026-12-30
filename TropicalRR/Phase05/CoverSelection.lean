module
public import TropicalRR.Phase05.OpenSelection
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable {I : Type v} [Fintype I] {M : Submodule T (X → T)}

theorem sumSections (f : I → X → T) (m : ∀ i, f i ∈ M) :
    ∑ i, f i ∈ M := M.sum_mem (fun i _ => m i)

theorem leastSum (f : I → X → T) (i : I) : ∑ j, f j ≤ f i := by
  intro x
  rw [Finset.sum_apply]
  exact sumBelow _ _ (Finset.mem_univ _)

theorem sumAbove (f : I → X → T) (x : X) (b : T) (h : ∀ i, b ≤ f i x) :
    b ≤ (∑ i, f i) x := by
  rw [Finset.sum_apply,leTropicalSum]
  exact fun i _ => h i

theorem requestCoeff (p : I ↪ X) (m : I → ℕ) (i : I) :
    requests p m (p i) = (m i:ℤ) := by
  rw [requests,Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact Finsupp.single_eq_same
  intro j _ n
  exact Finsupp.single_eq_of_ne (fun h => n (p.injective h.symm))

theorem requestLe (p : I ↪ X) (m : I → ℕ) {E : Divisor X} (h : Effective E)
    (a : ∀ i, (m i:ℤ) ≤ E (p i)) : requests p m ≤ E := by
  intro x
  by_cases b : x ∈ range p
  · obtain ⟨i,rfl⟩ := b
    rw [requestCoeff]
    exact a i
  have k : requests p m x = 0 := by
    rw [requests,Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (fun e => b ⟨j,e.symm⟩)
  rw [k]
  exact h x

variable [MetricSpace X] {D : Divisor X}

omit [Fintype I] in
theorem realizeFailure (g : IsMetricGraph X) (p : I → X) (m : I → ℕ)
    (i : I) (t : I → ℝ) (bad : t ∉ deficient D M p m i) :
    ∃ f : RationalFunction X, tropicalize f.val ∈ M ∧
    (∀ j, t j ≤ f.val (p j)) ∧ f.val (p i) = t i ∧ (m i:ℤ) ≤ (D + principal f) (p i) := by
  change ¬ ∀ f : RationalFunction X, FiniteSection D f → tropicalize f.val ∈ M →
    (∀ j, f.val (p i) - t i ≤ f.val (p j) - t j) → (D + principal f) (p i) < (m i : ℤ) at bad
  push Not at bad
  obtain ⟨f,_,k,w,r⟩ := bad
  obtain ⟨u,h,v⟩ := shiftRat g f (t i - f.val (p i))
  have eq : u.val = fun x => f.val x + (t i - f.val (p i)) := funext h
  refine ⟨u,by rw [eq]; exact plusMem k _,?_,by rw [h]; linarith,by rwa [v]⟩
  intro j
  rw [h]
  linarith [w j]

theorem deficitCover [Nonempty I] (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (p : I ↪ X) (m : I → ℕ) (test : subTest D (requests p m) M)
    (t : I → ℝ) : ∃ i, t ∈ deficient D M p m i := by
  by_contra! bad
  choose f h lo eq cnt using fun i => realizeFailure g p m i t (bad i)
  let v := fun i => tropicalize (f i).val
  have mem : (∑ i, v i) ∈ M := sumSections _ h
  obtain ⟨i⟩ := ‹Nonempty I›
  have n : (∑ j, v j) ≠ 0 := by
    intro e
    have l := leastSum v i (p i)
    rw [e] at l
    exact scalarNe _ (le_antisymm (MinTropical.le_zero _) l)
  obtain ⟨u,b,w⟩ := sectionRep sub ⟨_,mem⟩ (fun e => n (congrArg Subtype.val e))
  change (∑ j, v j) = tropicalize u.val at w
  refine test.2 ⟨u,b,w ▸ mem,requestLe p m b ?_⟩
  intro j
  have le : ∀ x, u.val x ≤ (f j).val x :=
    tropLe.mp (w.symm.trans_le (leastSum v j))
  have hit : u.val (p j) = (f j).val (p j) := by
    apply le_antisymm (le _)
    rw [eq j]
    apply scalarLe.mp
    have a := sumAbove v (p j) (scalar (t j)) (fun k => scalarLe.mpr (lo k j))
    rw [w] at a
    exact a
  exact (cnt j).trans (add_le_add le_rfl (touching u (f j) le (p j) hit))

end TropicalRR.After026
