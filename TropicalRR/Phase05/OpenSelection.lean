module
public import TropicalRR.Phase05.Simple
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open scoped UniformConvergence
variable {I : Type v} [MetricSpace X] {D : Divisor X} {M : Submodule T (X → T)}

def deficient (D : Divisor X) (M : Submodule T (X → T)) (p : I → X) (m : I → ℕ)
    (i : I) : Set (I → ℝ) :=
  {t | ∀ f : RationalFunction X, FiniteSection D f → tropicalize f.val ∈ M →
    (∀ j, f.val (p i) - t i ≤ f.val (p j) - t j) → (D + principal f) (p i) < (m i : ℤ)}

theorem deficitMono (p : I → X) (m : I → ℕ) (i : I) (t u : I → ℝ)
    (h : t ∈ deficient D M p m i) (l : t ≤ u) (e : t i = u i) :
    u ∈ deficient D M p m i := by
  intro f hf k w
  apply h f hf k
  intro j
  exact (congrArg (f.val (p i) - ·) e).trans_le ((w j).trans (sub_le_sub_left (l j) _))

theorem failureClosed (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (q : X) (p : I → X) (m : I → ℕ) (i : I) :
    IsClosed {w : (I → ℝ) × ↥(normalized D M q) |
      Finsupp.single (p i) (m i : ℤ) ≤ chips D w.2.val ∧
      ∀ j, UniformFun.toFun w.2.val (p i) - w.1 i ≤ UniformFun.toFun w.2.val (p j) - w.1 j} := by
  have c (j : I) : Continuous (fun w : (I → ℝ) × ↥(normalized D M q) =>
      UniformFun.toFun w.2.val (p j) - w.1 j) :=
    ((valueContinuous _).comp (continuous_subtype_val.comp continuous_snd)).sub
      ((continuous_apply j).comp continuous_fst)
  exact (closedRequests g sub q (fun _ : I → ℝ => Finsupp.single (p i) (m i : ℤ))
    (fun _ _ => continuous_const)).inter (closedAll fun j => isClosed_le (c i) (c j))

theorem deficitOpen (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (cp : ∃ q, IsCompact (normalized D M q)) (p : I → X) (m : I → ℕ) (i : I) :
    IsOpen (deficient D M p m i) := by
  obtain ⟨q,b⟩ := cp
  let _ := isCompact_iff_compactSpace.mp b
  have a := isClosedMap_fst_of_compactSpace _ (failureClosed g sub q p m i)
  rw [← isClosed_compl_iff]
  refine Eq.mp (congrArg IsClosed ?_) a
  ext t
  constructor
  · rintro ⟨⟨t,v⟩,⟨r,w⟩,rfl⟩ bad
    obtain ⟨f,h,k,_,e⟩ := v.property
    have e' : v.val = UniformFun.ofFun f.val := e.symm
    dsimp only at r w
    rw [e',chipsEq] at r
    rw [e'] at w
    have hit := r (p i)
    rw [Finsupp.single_eq_same] at hit
    exact (bad f h k w).not_ge hit
  intro bad
  change ¬ ∀ f : RationalFunction X, FiniteSection D f → tropicalize f.val ∈ M →
    (∀ j, f.val (p i) - t i ≤ f.val (p j) - t j) → (D + principal f) (p i) < (m i : ℤ) at bad
  push Not at bad
  obtain ⟨f,h,k,w,r⟩ := bad
  refine ⟨⟨t,⟨_,sliceCenter g q h k⟩⟩,⟨?_,?_⟩,rfl⟩
  · change Finsupp.single (p i) (m i : ℤ) ≤ chips D (center q (UniformFun.ofFun f.val))
    rw [(centerMem g q f h).2]
    intro x
    rw [Finsupp.single_apply]
    split
    · subst x; exact r
    exact h x
  intro j
  change f.val (p i) - f.val q - t i ≤ f.val (p j) - f.val q - t j
  linarith [w j]

end TropicalRR.After026
