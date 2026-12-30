module
public import TropicalRR.Phase06.Propagation
public import TropicalRR.Phase05.VertexForms
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
open scoped UniformConvergence
variable [MetricSpace X] {D : Divisor X}

theorem ceilingEnds (M : Model X) (v : M.Vertex) (f : X → ℝ) :
    ceilingSum M (fun x => f x.val) v =
      ∑ i : M.EndAt v.val, ⌈(f (arm M i).dst - f v.val) / (arm M i).len⌉ := by
  let t : M.Height := fun x => f x.val
  let w (e : M.Edge) (r : Bool) := if r then ⌈-slope M t e⌉ else ⌈slope M t e⌉
  refine Eq.trans ?_ (Eq.trans (endSum M v.val w).symm ?_)
  · simp [ceilingSum,w,t,Model.start,Model.finish,Subtype.ext_iff]
  apply Finset.sum_congr rfl
  intro i _
  rw [← congrArg f (show (arm M i).src = v.val from i.property)]
  unfold arm
  cases i.val.2
  · rfl
  change ⌈-((f (M.edge i.val.1).dst - f (M.edge i.val.1).src) / (M.edge i.val.1).len)⌉ =
    ⌈(f (M.edge i.val.1).flip.dst - f (M.edge i.val.1).flip.src) / (M.edge i.val.1).len⌉
  rw [flipDst,flipSrc,← neg_div,neg_sub]

theorem finiteMatch (g : IsMetricGraph X) {f : X → ℝ} (h : ScalarSolution D (tropicalize f))
    (A : Finset X) :
    ∃ k : RationalFunction X, FiniteSection (canonical g - D) k ∧ ∀ x ∈ A, k.val x = f x := by
  obtain ⟨M,a,b,_⟩ := simpleRefinement g.some (D.support ∪ A)
  have d : Supports M D := fun _ e => b (Finset.mem_union_left _ e)
  have u := supportSub (canonicalSupported g M) d
  have bound (v : M.Vertex) : ceilingSum M (fun x => f x.val) v ≤ (canonical g - D) v.val := by
    obtain ⟨S,z,e,c⟩ := exactStar a d v.property
    rw [ceilingEnds,← Equiv.sum_comp e]
    have l := (scalarCut g D S f).mp (h S)
    simpa only [c,z] using l
  obtain ⟨k,p,w⟩ := (extension M _ u _).1.mpr bound
  exact ⟨k,p,fun x hx => w ⟨x,b (Finset.mem_union_right _ hx)⟩⟩

theorem allMatch (g : IsMetricGraph X) (E : Divisor X) (f : X → ℝ)
    (h : ∀ A : Finset X, ∃ k : RationalFunction X, FiniteSection E k ∧
      ∀ x ∈ A, k.val x = f x) : tropicalize f ∈ H0 E := by
  obtain ⟨q,c⟩ := fullCompact g E
  let L (A : Finset X) := normalized E (H0 E) q ∩
    {w | ∀ x ∈ A, UniformFun.toFun w x = f x - f q}
  have ne (A) : (L A).Nonempty := by
    obtain ⟨k,p,e⟩ := h (insert q A)
    obtain ⟨l,d,_,a⟩ := shiftFinite g k p (-f q)
    refine ⟨UniformFun.ofFun l.val,⟨l,a,.inr ⟨l,a,rfl⟩,?_,rfl⟩,?_⟩
    · rw [d,e _ (Finset.mem_insert_self _ _),add_neg_cancel]
    intro x hx
    change l.val x = _
    rw [d,e _ (Finset.mem_insert_of_mem hx),sub_eq_add_neg]
  have cp (A) : IsCompact (L A) :=
    c.inter_right (closedAll (fun x => closedAll (fun _ =>
      isClosed_eq (valueContinuous x) continuous_const)))
  have dir : Directed (· ⊇ ·) L := fun A B =>
    ⟨A ∪ B,fun _ a => ⟨a.1,fun x hx => a.2 x (Finset.mem_union_left _ hx)⟩,
      fun _ b => ⟨b.1,fun x hx => b.2 x (Finset.mem_union_right _ hx)⟩⟩
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    L dir ne cp (fun A => (cp A).isClosed)
  obtain ⟨k,p,_,_,rfl⟩ := (mem_iInter.mp hw ∅).1
  obtain ⟨l,e,_,a⟩ := shiftFinite g k p (f q)
  have v : l.val = f := by
    funext x
    have m : k.val x = f x - f q := (mem_iInter.mp hw {x}).2 x (Finset.mem_singleton_self _)
    rw [e,m,sub_add_cancel]
  exact .inr ⟨l,a,congrArg tropicalize v⟩

end TropicalRR.After036
