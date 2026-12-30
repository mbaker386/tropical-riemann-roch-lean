module
public import TropicalRR.Phase06.LoopShape
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable {a l : Chart X}

def loopAtlas (h : TailShape a l) (s : l.interior) : Atlas X where
  verts := {a.src,a.dst,l.run s.val}
  size := 3
  nonempty := by decide
  edge := ![a,l.before s,l.after s]
  left_mem := by
    intro i
    fin_cases i
    · exact Finset.mem_insert_self _ _
    · change l.src ∈ _
      simp [h.2.1]
    change (l.after s).src ∈ _
    simp [afterStart]
  right_mem := by
    intro i
    fin_cases i
    · change a.dst ∈ _
      simp
    · change l.run s.val ∈ _
      simp
    change (l.after s).dst ∈ _
    simp [afterFinish,h.2.2.1]

theorem avoidEnds {c : Chart X} (p : InjOn c.run c.dom) {x : X} (u : x ∈ c.openArc) :
    x ≠ c.src ∧ x ≠ c.dst := by
  obtain ⟨t,q,rfl⟩ := u
  exact ⟨fun e => q.1.ne' (p (Ioo_subset_Icc_self q) (zeroDom _) e),
    fun e => q.2.ne (p (Ioo_subset_Icc_self q) (lenDom _) e)⟩

theorem loopOff (h : TailShape a l) (s : l.interior) (i : Fin 3) :
    Disjoint ((loopAtlas h s).edge i).openArc (↑(loopAtlas h s).verts : Set X) := by
  apply disjoint_left.mpr
  intro x u v
  change x ∈ ({a.src,a.dst,l.run s.val} : Finset X) at v
  simp only [Finset.mem_insert,Finset.mem_singleton] at v
  fin_cases i
  · change x ∈ a.openArc at u
    obtain ⟨b,d⟩ := avoidEnds h.1 u
    rcases v with p|p|rfl
    · exact b p
    · exact d p
    exact d (tailJunction h (openInClosed _ u) ⟨_,Ioo_subset_Icc_self s.property,rfl⟩)
  · change x ∈ (l.before s).openArc at u
    rcases v with rfl|p|p
    · exact initialOff h (openInClosed _ (beforeIn s u))
    · exact circleOff h (beforeIn s u) p
    exact (avoidEnds (loopInj h s).1 u).2 p
  change x ∈ (l.after s).openArc at u
  rcases v with rfl|p|p
  · exact initialOff h (openInClosed _ (afterIn s u))
  · exact circleOff h (afterIn s u) p
  exact (avoidEnds (loopInj h s).2 u).1 (p.trans (afterStart s).symm)

theorem loopCover (h : TailShape a l) (s : l.interior) (x : X)
    (u : x ∉ (loopAtlas h s).verts) :
    ∃ i : Fin 3, x ∈ ((loopAtlas h s).edge i).openArc := by
  change x ∉ ({a.src,a.dst,l.run s.val} : Finset X) at u
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at u
  have p : x ∈ a.closedArc ∪ l.closedArc := by rw [h.2.2.2.2.2]; trivial
  rcases p with p|⟨t,q,rfl⟩
  · refine ⟨0,?_⟩
    exact by_contra fun n => (diffEnds p n).elim u.1 u.2.1
  rcases splitDom q with rfl|rfl|m
  · exact (u.2.1 h.2.1).elim
  · exact (u.2.1 h.2.2.1).elim
  rcases lt_trichotomy t s.val with b|b|b
  · exact ⟨1,t,⟨m.1,b⟩,rfl⟩
  · exact (u.2.2 (congrArg l.run b)).elim
  refine ⟨2,t-s.val,⟨sub_pos.mpr b,sub_lt_sub_right m.2 _⟩,?_⟩
  change l.run (s.val+(t-s.val)) = l.run t
  simp

theorem loopConnected (h : TailShape a l) (s : l.interior) : (loopAtlas h s).Connected := by
  let A := loopAtlas h s
  have b : (l.before s).src = a.dst := h.2.1
  have p (x : X) (hx : x ∈ A.verts) :
      Relation.ReflTransGen A.Adj x a.dst ∧ Relation.ReflTransGen A.Adj a.dst x := by
    change x ∈ ({a.src,a.dst,l.run s.val} : Finset X) at hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨.single ⟨(0 : Fin 3),.inl ⟨rfl,rfl⟩⟩,.single ⟨(0 : Fin 3),.inr ⟨rfl,rfl⟩⟩⟩
    · exact ⟨.refl,.refl⟩
    exact ⟨.single ⟨(1 : Fin 3),.inr ⟨rfl,b⟩⟩,.single ⟨(1 : Fin 3),.inl ⟨b,rfl⟩⟩⟩
  exact fun x hx y hy => (p x hx).1.trans (p y hy).2

def loopCells (h : TailShape a l) (s : l.interior) : Cells X where
  toAtlas := loopAtlas h s
  inj := by
    intro i
    change Fin 3 at i
    fin_cases i
    · exact h.1
    · exact (loopInj h s).1
    exact (loopInj h s).2
  off := loopOff h s
  disjoint := by
    intro i j ne
    change Fin 3 at i j
    obtain ⟨b,d,q⟩ := loopDis h s
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact b
    · exact d
    · exact b.symm
    · exact (ne rfl).elim
    · exact q
    · exact d.symm
    · exact q.symm
    exact (ne rfl).elim
  cover := loopCover h s
  connected := loopConnected h s

end TropicalRR.After036
