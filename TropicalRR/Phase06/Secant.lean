module
public import TropicalRR.Phase06.Sides
public import TropicalRR.Next.Chord
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo TropicalRR.Interval
variable [MetricSpace X] {D : Divisor X} {c : Chart X}

theorem armCoefficient (f : RationalFunction X) (h : Segment c)
    (s : c.interior) (nb : ¬ Branch (c.run s.val)) :
    InteriorCoeff c.len (f.val ∘ c.run) s.val (principal f (c.run s.val)) := by
  obtain ⟨m,o,e⟩ := principalDirs f _ (sides h s nb)
  have A : HasOutgoing f.val (c.after s) (m 0) := o 0
  have B : HasOutgoing f.val (c.before s).flip (m 1) := o 1
  obtain ⟨a,p,al,ha⟩ := A
  obtain ⟨b,q,bl,hb⟩ := B
  change a ≤ c.len - s.val at al
  refine ⟨m 1,m 0,⟨b,q,s.property.2.le,bl,?_⟩,
    ⟨a,p,s.property.1.le,by linarith,?_⟩,?_⟩
  · intro t ht
    rw [flipSrc] at hb
    exact hb t ht
  · intro t ht
    rw [show (c.after s).src = c.run s.val by simp [Chart.src,Chart.after]] at ha
    exact ha t ht
  · rw [e,Fin.sum_univ_two,add_comm]

theorem armSecant (f : RationalFunction X) (h : Segment c)
    (clear : ∀ y ∈ c.openArc, ¬Branch y ∧ 0 ≤ principal f y)
    {m : ℤ} (a : HasOutgoing f.val c m) :
    ⌈(f.val c.dst - f.val c.src) / c.len⌉ ≤ m := by
  let k := (f.val c.dst - f.val c.src) / c.len
  have eq : k * c.len = f.val c.dst - f.val c.src := div_mul_cancel₀ _ c.pos.ne'
  obtain ⟨r,p,b,e⟩ := a
  have z : (f.val ∘ c.run) 0 - k * 0 = (f.val ∘ c.run) c.len - k * c.len := by
    change f.val c.src - _ = f.val c.dst - _
    linarith
  have good (t : ℝ) (ht : t ∈ c.interior) :
      ∃ j, InteriorCoeff c.len (f.val ∘ c.run) t j ∧ 0 ≤ j := by
    obtain ⟨u,v⟩ := clear _ ⟨t,ht,rfl⟩
    exact ⟨_,armCoefficient f h ⟨t,ht⟩ u,v⟩
  have l := tiltMin ((ratContinuous f).comp_continuousOn h.2.1) good le_rfl le_rfl
    c.pos k z r ⟨p.le,b⟩
  change f.val c.src - k * 0 ≤ f.val (c.run r) - k * r at l
  rw [e r ⟨p.le,le_rfl⟩] at l
  apply Int.ceil_le.mpr
  exact le_of_mul_le_mul_right (by change k * r ≤ _; linarith) p

theorem finiteSolution (g : IsMetricGraph X) {f : RationalFunction X}
    (h : FiniteSection (canonical g - D) f) : ScalarSolution D (tropicalize f.val) := by
  intro S
  apply (scalarCut g D S f.val).mpr
  obtain ⟨m,a,e⟩ := principalDirs f _ S.directions
  have q : 0 ≤ (canonical g - D + principal f) S.center := h _
  rw [Finsupp.add_apply,e] at q
  apply le_trans _ (sub_nonneg.mp (show 0 ≤ (canonical g - D) S.center - ∑ i, m i by
    rwa [sub_eq_add_neg]))
  apply Finset.sum_le_sum
  intro i _
  rw [← (S.directions.1 i).2]
  apply armSecant f (S.directions.1 i).1 _ (a i)
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨nb,d⟩ := S.clear i _ ⟨t,ht,rfl⟩
  refine ⟨nb,?_⟩
  have l : 0 ≤ (canonical g - D + principal f) ((S.arm i).run t) := h _
  have k := canonicalDirections g (sides (S.directions.1 i).1 ⟨t,ht⟩ nb)
  rw [Finsupp.add_apply,Finsupp.sub_apply,k,d] at l
  simpa using l

end TropicalRR.After036
