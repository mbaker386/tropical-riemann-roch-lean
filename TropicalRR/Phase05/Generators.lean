module
public import TropicalRR.Phase05.FamilyMin
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable {M : Submodule T (X → T)}

theorem normGenerators [MetricSpace X] {D : Divisor X}
    (sub : (M : Set (X → T)) ⊆ H0 D) (n : M ≠ ⊥) (fg : M.FG) (q : X) :
    ∃ A : Finset (X → T), A.Nonempty ∧ ∃ v : ↥A → X → ℝ,
      (∀ i, tropicalize (v i) ∈ M) ∧ (∀ i, v i q = 0) ∧
      ∀ s ∈ M, ∃ c : ↥A → T, ∑ i, c i • tropicalize (v i) = s := by
  obtain ⟨G,e⟩ := fg
  let A := G.erase 0
  have h (i : ↥A) : ∃ u : X → ℝ, tropicalize u ∈ M ∧ u q = 0 ∧
      ∃ a : ℝ, scalar a • tropicalize u = i.val := by
    obtain ⟨z,w⟩ := Finset.mem_erase.mp i.property
    have m : i.val ∈ M := e ▸ Submodule.subset_span (show i.val ∈ (G : Set _) from w)
    obtain ⟨f,_,b⟩ := sectionRep sub ⟨i.val,m⟩ (fun r => z (congrArg Subtype.val r))
    change i.val = tropicalize f.val at b
    rw [b] at m ⊢
    refine ⟨_,minusMem m (f.val q),sub_self _,f.val q,?_⟩
    rw [plusReal]
    exact congrArg tropicalize (funext fun x => sub_add_cancel _ _)
  choose v m z t using h
  let S := range (fun i => tropicalize (v i))
  have incl : M ≤ Submodule.span T S := by
    rw [← e, Submodule.span_le]
    intro s hs
    by_cases r : s = 0
    · rw [r]; exact Submodule.zero_mem _
    let i : ↥A := ⟨s,Finset.mem_erase.mpr ⟨r,hs⟩⟩
    obtain ⟨a,b⟩ := t i
    change i.val ∈ Submodule.span T S
    rw [← b]
    exact (Submodule.span T S).smul_mem (scalar a)
      (Submodule.subset_span (show tropicalize (v i) ∈ S from ⟨i,rfl⟩))
  have rep (s) (w : s ∈ M) : ∃ c : ↥A → T, ∑ i, c i • tropicalize (v i) = s :=
    (Submodule.mem_span_range_iff_exists_fun T).mp (incl w)
  refine ⟨A,?_,v,m,z,rep⟩
  obtain ⟨s,w,u⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  obtain ⟨c,b⟩ := rep s w
  by_contra r
  have a : IsEmpty ↥A := ⟨fun i => r ⟨i.val,i.property⟩⟩
  exact u (by rw [← b,Finset.sum_of_isEmpty])

theorem capOne {B : ℝ} (b : 0 < B) {q : X} {f v : X → ℝ}
    (fv : ∀ x, |f x| < B) (vv : ∀ x, |v x| < B) (fz : f q = 0) (vz : v q = 0)
    (c : T) (h : tropicalize f ≤ c • tropicalize v) :
    ∃ a : Icc (0 : ℝ) (2*B+1), tropicalize f ≤ scalar a.val • tropicalize v ∧
      scalar a.val • tropicalize v ≤ c • tropicalize v := by
  have small : tropicalize f ≤ scalar (2*B+1) • tropicalize v := by
    rw [plusReal,tropLe]
    intro x
    linarith [(abs_lt.mp (fv x)).2,(abs_lt.mp (vv x)).1]
  rcases scalarCases c with rfl|⟨a,rfl⟩
  · refine ⟨⟨_,by constructor <;> linarith⟩,small,?_⟩
    rw [zero_smul]
    exact fun _ => MinTropical.le_zero _
  rw [plusReal,tropLe] at h
  have hz := h q
  rw [fz,vz,zero_add] at hz
  rcases le_total a (2*B+1) with lo|hi
  · refine ⟨⟨a,hz,lo⟩,?_,le_rfl⟩
    rw [plusReal,tropLe]
    exact h
  refine ⟨⟨2*B+1,by linarith,le_rfl⟩,small,?_⟩
  rw [plusReal,plusReal,tropLe]
  exact fun _ => add_le_add le_rfl hi

end TropicalRR.After026
