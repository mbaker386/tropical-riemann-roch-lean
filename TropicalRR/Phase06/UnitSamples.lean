module
public import TropicalRR.Phase06.IntervalExample
import Mathlib.Order.Interval.Set.Infinite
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
variable [MetricSpace X] {c : Chart X} {S : Set (X → T)}

def positiveChips (c : Chart X) (S : Set (X → T)) :=
  ∀ s ∈ c.dom, 0 < s → ∀ u : ℝ, ∃ f ∈ S, ∀ t ∈ c.dom, f (c.run t) = scalar (min t s + u)

theorem awayParameter (h : UnitInterval c) (A : Finset X) {a b : ℝ} (l : 0 ≤ a)
    (r : b ≤ c.len) (k : a < b) : ∃ t ∈ Ioo a b, c.run t ∉ A := by
  obtain ⟨z,_,_,e⟩ := inverseCoord h
  obtain ⟨t,ht,m⟩ := (Ioo_infinite k).exists_notMem_finset (A.image z)
  have d : t ∈ c.dom := ⟨l.trans ht.1.le,ht.2.le.trans r⟩
  exact ⟨t,ht,fun w => m (Finset.mem_image.mpr ⟨_,w,e t d⟩)⟩

theorem twoSamples (g : IsMetricGraph X) (h : UnitInterval c)
    (sub : S ⊆ H0 (point c.src)) (p : positiveChips c S) : SampleSize S 2 := by
  obtain ⟨s,l,r⟩ := exists_between c.pos
  obtain ⟨u,m,e⟩ := p s ⟨l.le,r.le⟩ l 0
  have every (x) : u x ≠ 0 := by
    obtain ⟨t,ht,rfl⟩ := coverInterval h x
    rw [e t ht]
    exact scalarNe _
  refine ⟨by decide,u,m,fun a => every c.src (congrFun a _),every,?_⟩
  intro A
  obtain ⟨a,⟨al,ar⟩,na⟩ := awayParameter h A le_rfl r.le l
  obtain ⟨b,⟨bl,br⟩,nb⟩ := awayParameter h A l.le le_rfl r
  have ha : a ∈ c.dom := ⟨al.le,(ar.trans r).le⟩
  have hb : b ∈ c.dom := ⟨(l.trans bl).le,br.le⟩
  have n : c.run a ≠ c.run b := fun t => (ar.trans bl).ne (h.1.1 ha hb t)
  let j : Fin 2 ↪ X := ⟨![c.run a,c.run b],by
    intro i k d
    fin_cases i <;> fin_cases k
    · rfl
    · exact (n d).elim
    · exact (n d.symm).elim
    · rfl⟩
  refine ⟨j,?_,?_⟩
  · intro i
    fin_cases i
    · exact na
    · exact nb
  intro v hv w x
  rcases sub hv with z|⟨f,k,d⟩
  · rw [z]; exact MinTropical.le_zero _
  obtain ⟨t,ht,rfl⟩ := coverInterval h x
  have A1 : u (c.run a) ≤ v (c.run a) := w 0
  have A2 : u (c.run b) ≤ v (c.run b) := w 1
  rw [← d,tropicalize,e a ha,scalarLe,min_eq_left ar.le,add_zero] at A1
  rw [← d,tropicalize,e b hb,scalarLe,min_eq_right bl.le,add_zero] at A2
  obtain ⟨y,_,V,_⟩ := unitForm g h k
  rw [V _ ha] at A1
  rw [V _ hb] at A2
  rw [e _ ht,← d,tropicalize,scalarLe,V _ ht,add_zero]
  rcases min_choice t y with q|q
  · rw [q]
    linarith [min_le_left a y,min_le_left t s]
  rw [q]
  linarith [min_le_right b y,min_le_right t s]

theorem noSingleton (g : IsMetricGraph X) (h : UnitInterval c) (sub : S ⊆ H0 (point c.src))
    (p : positiveChips c S) : ¬ SampleSize S 1 := by
  rintro ⟨_,u,m,n,_,v⟩
  obtain ⟨f,k,d⟩ := (sub m).resolve_left n
  obtain ⟨s,hs,w,_⟩ := unitForm g h k
  obtain ⟨j,a,b⟩ := v {c.run s}
  obtain ⟨t,ht,r⟩ := coverInterval h (j 0)
  have ne : t ≠ s := fun e => a 0 (Finset.mem_singleton.mpr (r.symm.trans (congrArg c.run e)))
  let z := f.val c.src
  have val (x) (hx : x ∈ c.dom) : u (c.run x) = scalar (min x s + z) := by
    rw [← d,tropicalize,w _ hx]
  have bad (y : ℝ) (hy : y ∈ c.dom) (py : 0 < y) (q : ℝ)
      (eq : min t y + q = min t s + z) (lt : min s y + q < s + z) : False := by
    obtain ⟨l,m',e⟩ := p y hy py q
    have hle (i : Fin 1) : u (j i) ≤ l (j i) := by
      rw [Subsingleton.elim i 0,← r,val _ ht,e _ ht,eq]
    have H := b l m' hle (c.run s)
    rw [val s hs,e s hs,scalarLe,min_self] at H
    exact lt.not_ge H
  rcases ne.lt_or_gt with q|q
  · obtain ⟨y,l,r⟩ := exists_between q
    have ypos := ht.1.trans_lt l
    apply bad y ⟨ypos.le,r.le.trans hs.2⟩ ypos z
    · rw [min_eq_left l.le,min_eq_left q.le]
    rw [min_eq_right r.le]
    linarith
  apply bad t ht (hs.1.trans_lt q) (s+z-t)
  · rw [min_self,min_eq_right q.le]; linarith
  rw [min_eq_left q.le]
  linarith

theorem pointSampleDimension (g : IsMetricGraph X) (h : UnitInterval c)
    (sub : S ⊆ H0 (point c.src)) (p : positiveChips c S) :
    evaluationDimension S = 2 := by
  have k := twoSamples g h sub p
  obtain ⟨_,u,m,n,_⟩ := k
  have l := (sampleAttainment S ⟨u,m,n⟩).2 2
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by simp,l]
  refine ⟨twoSamples g h sub p,fun j q => ?_⟩
  have a := q.1
  by_contra! b
  have e : j = 1 := by omega
  exact noSingleton g h sub p (e ▸ q)

end TropicalRR.After036
