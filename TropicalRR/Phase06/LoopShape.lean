module
public import TropicalRR.Phase06.LoopData
public import TropicalRR.Phase06.ArmMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable {a l : Chart X}

def TailShape (a l : Chart X) : Prop :=
  InjOn a.run a.dom ∧ l.src = a.dst ∧ l.dst = a.dst ∧ InjOn l.run (Ico 0 l.len) ∧
    a.closedArc ∩ l.closedArc = {a.dst} ∧ a.closedArc ∪ l.closedArc = univ

theorem tailShape [MetricSpace X] (h : TailAndCircle a l) : TailShape a l := by
  obtain ⟨v,_,s,t,_,i,_,m,w⟩ := h
  exact ⟨v.1,s,t,i,m,w⟩

theorem circleOff (h : TailShape a l) {x} (u : x ∈ l.openArc) : x ≠ a.dst := by
  obtain ⟨t,p,rfl⟩ := u
  intro e
  exact p.1.ne' (h.2.2.2.1 ⟨p.1.le,p.2⟩ ⟨le_rfl,l.pos⟩ (e.trans h.2.1.symm))

theorem circleRight (h : TailShape a l) : InjOn l.run (Ioc 0 l.len) := by
  intro x hx y hy e
  have k : l.run l.len = a.dst := h.2.2.1
  rcases hx.2.eq_or_lt with rfl|p <;> rcases hy.2.eq_or_lt with rfl|q
  · rfl
  · exact (circleOff h ⟨y,⟨hy.1,q⟩,rfl⟩ (e.symm.trans k)).elim
  · exact (circleOff h ⟨x,⟨hx.1,p⟩,rfl⟩ (e.trans k)).elim
  exact h.2.2.2.1 ⟨hx.1.le,p⟩ ⟨hy.1.le,q⟩ e

theorem afterStart (s : l.interior) : (l.after s).src = l.run s.val := by
  simp [Chart.src,Chart.after]

theorem afterFinish (s : l.interior) : (l.after s).dst = l.dst := by
  simp [Chart.dst,Chart.after]

theorem beforeIn (s : l.interior) : (l.before s).openArc ⊆ l.openArc := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨hx.1,lt_trans hx.2 s.property.2⟩,rfl⟩

theorem afterIn (s : l.interior) : (l.after s).openArc ⊆ l.openArc := by
  rintro _ ⟨x,hx,rfl⟩
  change 0 < x ∧ x < l.len - s.val at hx
  exact ⟨s.val+x,⟨add_pos s.property.1 hx.1,by linarith [hx.2]⟩,rfl⟩

theorem tailJunction (h : TailShape a l) {x} (p : x ∈ a.closedArc) (q : x ∈ l.closedArc) :
    x = a.dst :=
  show x ∈ ({a.dst} : Set X) from h.2.2.2.2.1 ▸ (show x ∈ a.closedArc ∩ l.closedArc from ⟨p,q⟩)

theorem initialNe (h : TailShape a l) : a.src ≠ a.dst :=
  fun e => a.pos.ne (h.1 (zeroDom a) (lenDom a) e)

theorem initialOff (h : TailShape a l) : a.src ∉ l.closedArc :=
  fun q => initialNe h (tailJunction h ⟨_,zeroDom a,rfl⟩ q)

theorem loopInj (h : TailShape a l) (s : l.interior) :
    InjOn (l.before s).run (l.before s).dom ∧ InjOn (l.after s).run (l.after s).dom := by
  have b : (l.before s).dom ⊆ Ico 0 l.len := fun _ p => ⟨p.1,lt_of_le_of_lt p.2 s.property.2⟩
  refine ⟨h.2.2.2.1.mono b,?_⟩
  have m (x) (hx : x ∈ (l.after s).dom) : s.val+x ∈ Ioc 0 l.len :=
    ⟨add_pos_of_pos_of_nonneg s.property.1 hx.1,(afterDom s hx).2⟩
  exact fun x hx y hy e => add_left_cancel (circleRight h (m x hx) (m y hy) e)

theorem loopDis (h : TailShape a l) (s : l.interior) :
    Disjoint a.openArc (l.before s).openArc ∧ Disjoint a.openArc (l.after s).openArc ∧
    Disjoint (l.before s).openArc (l.after s).openArc := by
  have d : Disjoint a.openArc l.openArc := disjoint_left.mpr fun _ p q =>
    circleOff h q (tailJunction h (openInClosed _ p) (openInClosed _ q))
  refine ⟨d.mono_right (beforeIn s),d.mono_right (afterIn s),disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  change 0 < x ∧ x < s.val at hx
  change 0 < y ∧ y < l.len-s.val at hy
  have z := h.2.2.2.1 (show s.val+y ∈ Ico 0 l.len from
    ⟨(add_pos s.property.1 hy.1).le,by linarith [hy.2]⟩)
    ⟨hx.1.le,hx.2.trans s.property.2⟩ e
  linarith [hx.2,hy.1]

end TropicalRR.After036
