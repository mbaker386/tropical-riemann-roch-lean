module
public import TropicalRR.Phase06.TailCoordinate
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {a l : Chart X} {f : RationalFunction X}

theorem tailChips (g : IsMetricGraph X) (h : TailAndCircle a l) (s : ℝ) (hs : s ∈ a.dom) :
    ∃ k : RationalFunction X, (∀ t ∈ a.dom, k.val (a.run t) = min t s) ∧
      point a.src + principal k = point (a.run s) := by
  obtain ⟨z,b,v,_,d⟩ := tailCoordinate g h
  obtain ⟨k,q,e⟩ := chipFunction g h.1 (tailRegular g h) v b d hs
  exact ⟨k,fun t ht => by rw [q,v t ht],e⟩

theorem onTail (g : IsMetricGraph X) (h : TailAndCircle a l)
    (m : FiniteSection (point a.src) f) :
    ∃ s ∈ a.dom, point a.src + principal f = point (a.run s) := by
  obtain ⟨x,e⟩ := chipOf m
  rcases tailCover (tailShape h) x with ⟨s,hs,rfl⟩|q
  · exact ⟨s,hs,e⟩
  by_cases o : x ∈ l.openArc
  · obtain ⟨s,p,rfl⟩ := o
    have k : (point a.src + principal f) (l.run s) = 0 := (circleCut g h ⟨s,p⟩ m).2
    rw [e] at k
    simp [point] at k
  have d : x = a.dst := (diffEnds q o).elim (fun t => t.trans h.2.2.1)
    (fun t => t.trans h.2.2.2.1)
  exact ⟨_,lenDom a,e.trans (congrArg point d)⟩

theorem tailSystem (g : IsMetricGraph X) (h : TailAndCircle a l) :
    completeSystem (point a.src) = point '' a.closedArc := by
  ext D
  constructor
  · rintro ⟨m,f,rfl⟩
    obtain ⟨s,hs,e⟩ := onTail g h (f := f) m
    exact ⟨_,⟨s,hs,rfl⟩,e.symm⟩
  rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
  obtain ⟨k,_,e⟩ := tailChips g h s hs
  exact ⟨pointNonneg _,k,e.symm⟩

theorem tailForm (g : IsMetricGraph X) (h : TailAndCircle a l)
    (m : FiniteSection (point a.src) f) :
    ∃ s ∈ a.dom, ∀ t ∈ a.dom, f.val (a.run t) = min t s + f.val a.src := by
  have r : point a.src + principal f ∈ completeSystem (point a.src) := ⟨m,f,rfl⟩
  rw [tailSystem g h] at r
  obtain ⟨_,⟨s,hs,rfl⟩,e⟩ := r
  obtain ⟨k,q,w⟩ := tailChips g h s hs
  obtain ⟨d,b⟩ := samePrincipal (f := f) (z := k) (add_left_cancel (e.symm.trans w.symm))
  have p : f.val a.src = d := by
    rw [b,Chart.src,q _ (zeroDom a),min_eq_left hs.1,zero_add]
  exact ⟨s,hs,fun t ht => by rw [p,b,q t ht]⟩

theorem circleValue (g : IsMetricGraph X) (h : TailAndCircle a l) :
    ∀ y ∈ H0 (point a.src), ∀ x ∈ l.closedArc, y x = y a.dst := by
  rintro _ (rfl|⟨k,m,rfl⟩) x p
  · rfl
  exact congrArg scalar (constantOnCircle g h m x p)

theorem oneCircleSample (g : IsMetricGraph X) (h : TailAndCircle a l)
    {z : RationalFunction X} (v : ∀ t ∈ a.dom, z.val (a.run t) = t)
    (w : ∀ x ∈ l.closedArc, z.val x = a.len) (x : X) (hx : x ∈ l.closedArc)
    (s : X → T) (m : s ∈ H0 (point a.src)) (b : tropicalize z.val x ≤ s x) :
    ∀ y, tropicalize z.val y ≤ s y := by
  rw [circleValue g h s m x hx] at b
  intro y
  rcases m with rfl|⟨f,k,rfl⟩
  · exact le_top
  rcases tailCover (tailShape h) y with ⟨t,p,rfl⟩|r
  · obtain ⟨u,hu,e⟩ := tailForm g h k
    change scalar (z.val x) ≤ scalar (f.val (a.run a.len)) at b
    rw [scalarLe,w x hx,e _ (lenDom a),min_eq_right hu.2] at b
    rw [tropicalize,tropicalize,scalarLe,v t p,e t p]
    rcases min_choice t u with d|d <;> rw [d] <;> linarith [p.2,hu.2]
  rw [tropicalize,tropicalize,w _ r,constantOnCircle g h k y r]
  simpa only [tropicalize,w _ hx] using b

theorem tailDimension (g : IsMetricGraph X) (h : TailAndCircle a l) : h0 (point a.src) = 1 := by
  obtain ⟨z,_,v,w,d⟩ := tailCoordinate g h
  have m : tropicalize z.val ∈ H0 (point a.src) :=
    .inr ⟨z,by rw [FiniteSection,d,add_comm,sub_add_cancel]; exact pointNonneg _,rfl⟩
  have n : tropicalize z.val ≠ 0 := fun e => scalarNe _ (congrFun e a.src)
  have k := (sampleAttainment _ ⟨_,m,n⟩).2 1
  rw [h0,show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by simp,k]
  refine ⟨⟨by decide,_,m,n,fun _ => scalarNe _,?_⟩,fun _ q => q.1⟩
  intro A
  have inf : l.openArc.Infinite :=
    (Ioo_infinite l.pos).image (h.2.2.2.2.2.1.mono Ioo_subset_Ico_self)
  obtain ⟨x,hx,out⟩ := inf.exists_notMem_finset A
  exact ⟨⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩,fun _ => out,
    fun s u b => oneCircleSample g h v w x (openInClosed _ hx) s u (b 0)⟩

end TropicalRR.After036
