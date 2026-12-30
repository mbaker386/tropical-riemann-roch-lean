module
public import TropicalRR.Next.Chord
public import TropicalRR.Heights
public import TropicalRR.Proofs.Geometry.Paste
public import TropicalRR.Proofs.Interval.Sharp

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open TropicalRR.Interval I01
variable {L a b : ℝ} {f g : ℝ → ℝ}

theorem plCongr (A : IntegralPL L f) (e : EqOn g f (Icc 0 L)) : IntegralPL L g := by
  obtain ⟨p,m,u⟩ := A
  refine ⟨p,m,?_⟩
  intro i s h
  obtain ⟨l,d,r⟩ := bounds p i
  rw [e (Icc_subset_Icc l r h),e (show p.lo i ∈ Icc 0 L from ⟨l,d.le.trans r⟩),u i s h]

theorem sharpCopy (p : 0 < L) (e : EqOn f (sharp L a b) (Icc 0 L)) :
    IntegralPL L f ∧ ConcaveOn ℝ (Icc 0 L) f ∧
    rightVal L f 0 = ⌈secant L a b⌉ ∧ leftVal L f L = ⌈-secant L a b⌉ := by
  obtain ⟨c,r,l,_⟩ := sharpInterpolation L a b p
  refine ⟨plCongr c.2.2.1 e,c.2.2.2.congr e.symm,rightVal_eq ?_,leftVal_eq ?_⟩
  · obtain ⟨d,h,i,j,w⟩ := r
    refine ⟨d,h,i,j,fun t ht => ?_⟩
    rw [e (show 0+t ∈ Icc 0 L by constructor <;> linarith [ht.1,ht.2]),
        e (left_mem_Icc.mpr p.le),w t ht]
  obtain ⟨d,h,i,j,w⟩ := l
  refine ⟨d,h,i,j,fun t ht => ?_⟩
  rw [e (show L-t ∈ Icc 0 L by constructor <;> linarith [ht.1,ht.2]),
      e (right_mem_Icc.mpr p.le),w t ht]

variable [MetricSpace X] (M : Model X) (t : M.Height)

theorem pastedSharp : ∃ f : RationalFunction X, Interpolates M t f.val ∧
    ExtendsHeight M t f.val ∧
    (∀ e, ConcaveOn ℝ (M.edge e).dom (f.val ∘ (M.edge e).run)) ∧
    ∀ v : M.Vertex, principal f v.val = -ceilingSum M t v := by
  let base := fun x => if h : x ∈ M.verts then t ⟨x,h⟩ else 0
  let F := fun (e : M.Edge) => sharp (M.edge e).len (t (M.start e)) (t (M.finish e))
  have ends (e : M.Edge) := (sharpInterpolation _ (t (M.start e)) (t (M.finish e)) (M.edge e).pos).1
  have l (e : M.Edge) : F e 0 = base (M.edge e).src := by
    rw [show base _ = _ from dite_eq_left (M.left_mem e)]
    exact (ends e).1
  have r (e : M.Edge) : F e (M.edge e).len = base (M.edge e).dst := by
    rw [show base _ = _ from dite_eq_left (M.right_mem e)]
    exact (ends e).2.1
  obtain ⟨f,h,j⟩ := paste M.toCells base F l r
  have c (e : M.Edge) := sharpCopy (a := t (M.start e)) (b := t (M.finish e))
    (f := f ∘ (M.edge e).run) (M.edge e).pos (fun _ h => j e _ h)
  let k : RationalFunction X := ⟨f,assemble M fun e => (c e).1⟩
  refine ⟨k,j,fun x => (h _ x.property).trans (dite_eq_left x.property),fun e => (c e).2.1,?_⟩
  intro v
  rw [vertexFormula,ceilingSum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro e _
  rw [show k.val = f from rfl,(c e).2.2.1,(c e).2.2.2]
  rfl

theorem concaveBound (D : Divisor X) (f : RationalFunction X) (h : ExtendsHeight M t f.val)
    (u : ∀ e, ConcaveOn ℝ (M.edge e).dom (f.val ∘ (M.edge e).run)) (v : M.Vertex) :
    (D + principal f) v.val ≤ D v.val - ceilingSum M t v := by
  rw [Finsupp.add_apply,vertexFormula,ceilingSum,sub_eq_add_neg]
  apply add_le_add le_rfl
  apply neg_le_neg
  apply Finset.sum_le_sum
  intro e _
  have p := (M.edge e).pos
  have pl := onEdge M f e
  obtain ⟨l,r⟩ := compareEnds p
    (show ConcaveExtension _ (t (M.start e)) (t (M.finish e)) (f.val ∘ (M.edge e).run)
      from ⟨h (M.start e),h (M.finish e),pl,u e⟩) _ _ (rightAt pl ⟨le_rfl,p⟩) (leftAt pl ⟨p,le_rfl⟩)
  exact add_le_add (by split <;> first | exact l | exact le_rfl)
    (by split <;> first | exact r | exact le_rfl)

theorem openDisjoint {D : Divisor X} (h : Supports M D) (e : M.Edge) :
    Disjoint (M.edge e).openArc (supp D) := (M.off e).mono_right h

theorem extension :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (D : Divisor X), Supports M D →
    ∀ t : M.Height,
    ((∃ f : RationalFunction X, FiniteSection D f ∧ ExtendsHeight M t f.val) ↔
      ∀ v : M.Vertex, ceilingSum M t v ≤ D v.val) ∧
    (∃ f : RationalFunction X, Interpolates M t f.val ∧ ExtendsHeight M t f.val ∧
      (∀ x ∉ M.verts, 0 ≤ (D + principal f) x) ∧
      (∀ v : M.Vertex, (D + principal f) v.val = D v.val - ceilingSum M t v) ∧
      ((∀ v : M.Vertex, ceilingSum M t v ≤ D v.val) → FiniteSection D f)) ∧
    (∀ f : RationalFunction X, ExtendsHeight M t f.val →
      (∀ e, ConcaveOn ℝ (M.edge e).dom (f.val ∘ (M.edge e).run)) →
      ∀ v : M.Vertex, (D + principal f) v.val ≤ D v.val - ceilingSum M t v) ∧
    (∀ f : RationalFunction X, FiniteSection D f → ExtendsHeight M t f.val →
      ∀ v : M.Vertex, (D + principal f) v.val ≤ D v.val - ceilingSum M t v) := by
  intro X _ M D h t
  obtain ⟨f,w,a,c,q⟩ := pastedSharp M t
  have off (x : X) (n : x ∉ M.verts) : 0 ≤ (D + principal f) x := by
    obtain ⟨e,k⟩ := M.cover x n
    exact (onOpenEdge D M e (openDisjoint M h e) f).mpr (c e) x k
  have eq (v : M.Vertex) : (D + principal f) v.val = D v.val - ceilingSum M t v := by
    rw [Finsupp.add_apply,q,sub_eq_add_neg]
  have ok (g : ∀ v : M.Vertex, ceilingSum M t v ≤ D v.val) : FiniteSection D f := by
    intro x
    by_cases m : x ∈ M.verts
    · exact (sub_nonneg.mpr (g ⟨x,m⟩)).trans_eq (eq ⟨x,m⟩).symm
    exact off x m
  have nec (k : RationalFunction X) (s : FiniteSection D k) (r : ExtendsHeight M t k.val) :=
    concaveBound M t D k r fun e =>
      (onOpenEdge D M e (openDisjoint M h e) k).mp (fun x _ => s x)
  refine ⟨⟨?_,fun g => ⟨f,ok g,a⟩⟩,⟨f,w,a,off,eq,ok⟩,concaveBound M t D,nec⟩
  rintro ⟨k,s,r⟩ v
  exact sub_nonneg.mp (le_trans (s v.val) (nec k s r v))

end TropicalRR.Next
