module
public import TropicalRR.Phase06.UnitSamples
public import TropicalRR.Phase05.DegreeSeries
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {c : Chart X} {D : Divisor X}
abbrev kept (D : Divisor X) (f : X → T) :=
  f ∈ H0 D ∧ ¬ ∃ r : ℝ, ∀ x, f x = scalar r

theorem keptOfLt {f : X → T} (m : f ∈ H0 D) {a b : X} (l : f a < f b) : kept D f := by
  refine ⟨m,?_⟩
  rintro ⟨r,e⟩
  exact l.ne ((e a).trans (e b).symm)

theorem keptStrict (g : IsMetricGraph X) (h : UnitInterval c) {f : X → T}
    (m : kept (point c.src) f) (n : f ≠ 0) : f c.src < f c.dst := by
  obtain ⟨k,u,rfl⟩ := m.1.resolve_left n
  obtain ⟨s,p,w,_⟩ := unitForm g h u
  have z : 0 < s := p.1.lt_of_ne fun e => m.2 ⟨k.val c.src,fun x => by
    obtain ⟨t,q,rfl⟩ := coverInterval h x
    rw [tropicalize,w _ q,← e,min_eq_right q.1,zero_add]⟩
  change scalar _ < scalar (k.val (c.run c.len))
  rw [scalarStrict,w _ (lenDom _),min_eq_right p.2]
  exact lt_add_of_pos_left _ z

def nonconstantModule (g : IsMetricGraph X) (h : UnitInterval c) : Submodule T (X → T) where
  carrier := {f | kept (point c.src) f}
  zero_mem' := ⟨.inl rfl,fun ⟨r,e⟩ => scalarNe r (e c.src).symm⟩
  add_mem' := by
    intro f k mf mk
    by_cases a : f = 0
    · rwa [a,zero_add]
    by_cases b : k = 0
    · rwa [b,add_zero]
    have p := keptStrict g h mf a
    have q := keptStrict g h mk b
    apply keptOfLt (addSections _ _ _ mf.1 mk.1) (a := c.src) (b := c.dst)
    change min (f c.src) (k c.src) < min (f c.dst) (k c.dst)
    exact lt_min ((min_le_left _ _).trans_lt p) ((min_le_right _ _).trans_lt q)
  smul_mem' := by
    intro t f m
    rcases scalarCases t with rfl|⟨u,rfl⟩
    · rw [zero_smul]
      exact ⟨.inl rfl,fun ⟨r,e⟩ => scalarNe r (e c.src).symm⟩
    by_cases a : f = 0
    · rwa [a,smul_zero,← a]
    obtain ⟨R,e,_⟩ := sectionModule g (point c.src)
    apply keptOfLt (e.subset (R.smul_mem (scalar u) (e.symm.subset m.1))) (a := c.src) (b := c.dst)
    change scalar u * f c.src < scalar u * f c.dst
    rw [← not_le,multOrder,not_le]
    exact keptStrict g h m a

theorem positiveUnit (g : IsMetricGraph X) (h : UnitInterval c) {s : ℝ} (a : s ∈ c.dom)
    (b : 0 < s) (u : ℝ) :
    ∃ f : RationalFunction X, FiniteSection (point c.src) f ∧
      tropicalize f.val ∈ nonconstantModule g h ∧ point c.src + principal f = point (c.run s) ∧
      ∀ t ∈ c.dom, f.val (c.run t) = min t s + u := by
  obtain ⟨k,e,d⟩ := unitChips g h s a
  have m : FiniteSection (point c.src) k := by rw [FiniteSection,d]; exact pointNonneg _
  obtain ⟨f,w,p,z⟩ := shiftFinite g k m u
  refine ⟨f,z,?_,by rw [p,d],fun t ht => by rw [w,e _ ht]⟩
  apply keptOfLt (.inr ⟨f,z,rfl⟩) (a := c.src) (b := c.dst)
  change scalar (f.val (c.run 0)) < scalar (f.val (c.run c.len))
  rw [scalarStrict,w,w,e _ (zeroDom _),e _ (lenDom _),min_eq_left a.1,min_eq_right a.2]
  exact add_lt_add_left b _

theorem containsPositive (g : IsMetricGraph X) (h : UnitInterval c) :
    positiveChips c (nonconstantModule g h : Set (X → T)) := by
  intro s a b u
  obtain ⟨f,_,m,_,w⟩ := positiveUnit g h a b u
  exact ⟨_,m,fun t ht => congrArg scalar (w _ ht)⟩

theorem directUnitDimension (g : IsMetricGraph X) (h : UnitInterval c) : h0 (point c.src) = 2 :=
  pointSampleDimension g h (fun _ m => m) (by
    intro s a b u
    obtain ⟨f,m,w⟩ := containsPositive g h s a b u
    exact ⟨f,m.1,w⟩)

end TropicalRR.After036
