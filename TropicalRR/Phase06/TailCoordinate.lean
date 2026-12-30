module
public import TropicalRR.Phase06.CircleBound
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

theorem tailCover (h : TailShape a l) (x : X) : x ∈ a.closedArc ∨ x ∈ l.closedArc :=
  show x ∈ a.closedArc ∪ l.closedArc by rw [h.2.2.2.2.2]; trivial

theorem retractTail (h : TailShape a l) :
    ∃ z : X → ℝ, (∀ x, z x ∈ a.dom) ∧ (∀ t ∈ a.dom, z (a.run t) = t) ∧
      ∀ x ∈ l.closedArc, z x = a.len := by
  let z (x : X) := if p : x ∈ a.closedArc then Classical.choose p else a.len
  have u (x) (p : x ∈ a.closedArc) : z x ∈ a.dom ∧ a.run (z x) = x := by
    simp only [z,dite_eq_left p]
    exact Classical.choose_spec p
  have v (t) (p : t ∈ a.dom) : z (a.run t) = t := by
    have w := u (a.run t) ⟨t,p,rfl⟩
    exact h.1 w.1 p w.2
  refine ⟨z,fun x => ?_,v,fun x p => ?_⟩
  · by_cases b : x ∈ a.closedArc
    · exact (u x b).1
    simpa only [z,dite_eq_right b] using lenDom a
  by_cases b : x ∈ a.closedArc
  · rw [tailJunction h b p]
    exact v _ (lenDom _)
  simp only [z,dite_eq_right b]

variable [MetricSpace X]

theorem tailCoordinate (g : IsMetricGraph X) (h : TailAndCircle a l) :
    ∃ z : RationalFunction X, (∀ x, z.val x ∈ a.dom) ∧ (∀ t ∈ a.dom, z.val (a.run t) = t) ∧
      (∀ x ∈ l.closedArc, z.val x = a.len) ∧ principal z = point a.dst - point a.src := by
  obtain ⟨z,b,v,w⟩ := retractTail (tailShape h)
  let s : l.interior := ⟨_,midInt l⟩
  let M := tailModel g h s
  let m : Fin 3 → ℤ := ![1,0,0]
  have A : AffineOnModel M z m := by
    intro e t ht
    change Fin 3 at e
    fin_cases e
    · change z (a.run t) = z (a.run 0) + ((1 : ℤ) : ℝ) * t
      rw [v _ ht,v _ (zeroDom _)]
      simp
    · change z (l.run t) = z (l.run 0) + ((0 : ℤ) : ℝ) * t
      have p : t ∈ l.dom := ⟨ht.1,le_trans ht.2 s.property.2.le⟩
      rw [w _ ⟨_,p,rfl⟩,w _ ⟨_,zeroDom _,rfl⟩]
      simp
    change z (l.run (s.val+t)) = z (l.run (s.val+0)) + ((0 : ℤ) : ℝ) * t
    rw [w _ ⟨_,afterDom s ht,rfl⟩,w _ ⟨_,afterDom s (zeroDom _),rfl⟩]
    simp
  let k : RationalFunction X := ⟨z,M,m,A⟩
  refine ⟨k,b,v,w,?_⟩
  rw [principalEq k A]
  change (∑ e : Fin 3, contribution (M.edge e).src (M.edge e).dst (m e)) = _
  rw [Fin.sum_univ_three]
  simp [m,contribution]
  rfl

theorem tailRegular (g : IsMetricGraph X) (h : TailAndCircle a l) :
    ∀ y ∈ a.openArc, ¬Branch y := by
  let M := tailModel g h ⟨_,midInt l⟩
  intro y u
  have n : y ∉ M.verts := offArc M (0 : Fin 3) u
  obtain ⟨N,_,v,_⟩ := simpleRefinement M {y}
  have w : y ∈ N.verts := v (Finset.mem_singleton_self y)
  rw [branchNumber w,← markValence M N y w,Model.valence,ite_eq_right n]
  decide

end TropicalRR.After036
