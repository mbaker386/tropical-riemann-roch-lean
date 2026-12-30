module
public import TropicalRR.Phase06.Secant
public import TropicalRR.Phase05.Unit
public import TropicalRR.Phase05.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo TropicalRR.Interval
variable [MetricSpace X] {c : Chart X} {f z : RationalFunction X}

omit [MetricSpace X] in
theorem oneEffective {A : Divisor X} (a : Effective A) (e : degree A = 1) :
    ∃ x, A = point x := by
  obtain ⟨p,h⟩ := enumerate (k := 1) a e
  exact ⟨p 0,by simpa using h⟩

theorem chipOf {p : X} (h : FiniteSection (point p) f) :
    ∃ x, point p + principal f = point x :=
  oneEffective h (by rw [degreeAdd,pointDegree,principalDegree,add_zero])

theorem chipAt {p x : X} (h : FiniteSection (point p) f)
    (a : 0 < (point p + principal f) x) : point p + principal f = point x := by
  obtain ⟨y,e⟩ := chipOf h
  rw [e,point,Finsupp.single_apply] at a
  split at a
  · subst y; exact e
  exact (lt_irrefl _ a).elim

theorem samePrincipal (u : principal f = principal z) :
    ∃ a, ∀ x, f.val x = z.val x + a := by
  obtain ⟨b,p,q⟩ := rationalNeg z
  obtain ⟨k,e,v⟩ := rationalAdd f b
  obtain ⟨a,w⟩ := (constantIff k).mp (by rw [v,u,q,add_neg_cancel])
  refine ⟨a,fun x => ?_⟩
  have h := w x
  rw [e,p,Pi.add_apply,Pi.neg_apply] at h
  linarith

theorem chipCorner (h : Segment c) {s : ℝ} (p : s ∈ c.interior)
    (d : ¬Branch (c.run s)) (v : ∀ t ∈ c.dom, f.val (c.run t) = min t s) :
    principal f (c.run s) = 1 := by
  have l : leftOut c.len (f.val ∘ c.run) s (-1) := by
    refine ⟨s,p.1,p.2.le,le_rfl,fun t ht => ?_⟩
    have k : s-t ∈ c.dom := ⟨sub_nonneg.mpr ht.2,(sub_le_self _ ht.1).trans p.2.le⟩
    simp only [Function.comp_apply,v _ k,v _ (Ioo_subset_Icc_self p),
      min_eq_left (sub_le_self s ht.1),min_self,Int.cast_neg,Int.cast_one]
    linarith
  have r : rightOut c.len (f.val ∘ c.run) s 0 := by
    refine ⟨_,sub_pos.mpr p.2,p.1.le,by linarith,fun t ht => ?_⟩
    have k : s+t ∈ c.dom := ⟨add_nonneg p.1.le ht.1,by linarith [ht.2]⟩
    simp only [Function.comp_apply,v _ k,v _ (Ioo_subset_Icc_self p),
      min_eq_right (le_add_of_nonneg_right ht.1),min_self,Int.cast_zero,zero_mul,add_zero]
  have a := (I01.coefficient_iff l r _).mp (armCoefficient f h ⟨s,p⟩ d)
  simpa using a

theorem chipFunction (g : IsMetricGraph X) (h : Segment c) (nb : ∀ y ∈ c.openArc, ¬Branch y)
    (coord : ∀ t ∈ c.dom, z.val (c.run t) = t) (bound : ∀ x, z.val x ∈ c.dom)
    (div : principal z = point c.dst - point c.src) {s : ℝ} (hs : s ∈ c.dom) :
    ∃ k : RationalFunction X, (∀ x, k.val x = min (z.val x) s) ∧
      point c.src + principal k = point (c.run s) := by
  obtain ⟨a,b,v⟩ := rationalConst g s
  rcases splitDom hs with rfl|rfl|p
  · exact ⟨a,fun x => (b x).trans (min_eq_right (bound x).1).symm,
      by rw [v,add_zero]; rfl⟩
  · exact ⟨z,fun x => (min_eq_left (bound x).2).symm,
      by rw [div,add_comm,sub_add_cancel]; rfl⟩
  obtain ⟨k,e,l,r,_⟩ := (rationalCalculus z a).2.2.2
  have val (x : X) : k.val x = min (z.val x) s := by simp only [e,b]
  have mem : FiniteSection (point c.src) k := by
    have u : FiniteSection (point c.src) z := by
      rw [FiniteSection,div,add_comm,sub_add_cancel]
      exact pointNonneg _
    have w : FiniteSection (point c.src) a := by
      rw [FiniteSection,v,add_zero]
      exact pointNonneg _
    intro x
    rcases le_total (z.val x) (a.val x) with h|h
    · exact (u x).trans (add_le_add le_rfl (l x h))
    exact (w x).trans (add_le_add le_rfl (r x h))
  refine ⟨k,val,chipAt mem ?_⟩
  have q : principal k (c.run s) = 1 :=
    chipCorner h p (nb _ ⟨s,p,rfl⟩) (fun t ht => by rw [val,coord t ht])
  rw [Finsupp.add_apply,q]
  have : 0 ≤ point c.src (c.run s) := pointNonneg _ _
  omega

end TropicalRR.After036
