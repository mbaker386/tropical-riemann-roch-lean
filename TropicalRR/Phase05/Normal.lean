module
public import TropicalRR.Phase05.Least
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable {M : Submodule T (X → T)} {l k : Dual M} {u v : X → ℝ}

theorem scalarCuts {s t : T} (h : ∀ a : ℝ, scalar a ≤ s ↔ scalar a ≤ t) : s = t := by
  have applyCut {x y : T} (w : ∀ a : ℝ, scalar a ≤ x → scalar a ≤ y) : x ≤ y := by
    rcases scalarCases x with rfl|⟨b,rfl⟩
    · rcases scalarCases y with rfl|⟨b,rfl⟩
      · exact le_rfl
      have r := scalarLe.mp (w (b+1) (MinTropical.le_zero _))
      linarith
    exact w _ le_rfl
  exact le_antisymm (applyCut fun a => (h a).mp) (applyCut fun a => (h a).mpr)

theorem formUnique (a : normal M l u) (b : normal M k u) : l = k := by
  apply LinearMap.ext
  intro s
  exact scalarCuts fun t => (a.2.1 s t).trans (b.2.1 s t).symm

theorem normalLe (a : normal M l u) (b : normal M l v) : u ≤ v := by
  have h : scalar 0 ≤ l ⟨_,b.1⟩ := (b.2.1 _ _).mpr (fun x => by rw [add_zero]; exact le_rfl)
  intro x
  simpa only [add_zero] using scalarLe.mp ((a.2.1 _ _).mp h x)

theorem normalUnique (a : normal M l u) (b : normal M l v) : u = v :=
  le_antisymm (normalLe a b) (normalLe b a)

theorem normalUnit (a : normal M l u) (x : X) : l ⟨_,a.1⟩ = 1 := by
  rw [← scalarZero]
  refine scalarCuts (fun r => ?_)
  rw [a.2.1,scalarLe]
  constructor
  · intro h
    have w : u x + r ≤ u x := scalarLe.mp (h x)
    linarith
  intro h y
  exact scalarLe.mpr (show u y + r ≤ u y by linarith)

variable [MetricSpace X] {D : Divisor X}

theorem minPoint (g : IsMetricGraph X) (f : X → ℝ) (c : Continuous f) :
    ∃ x, ∀ y, f x ≤ f y := by
  let _ := compactModel (Classical.choice g)
  let _ := graphPoint g
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty c.continuousOn
  exact ⟨x,fun y => h (mem_univ y)⟩

theorem normalOfThreshold (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (hu : tropicalize u ∈ M)
    (h : ∀ s : M, ∀ a : ℝ, scalar a ≤ l s ↔ ∀ x, scalar (u x + a) ≤ s.val x) :
    normal M l u := by
  refine ⟨hu,h,?_⟩
  intro s n
  obtain ⟨f,_,e⟩ := sectionRep sub s n
  obtain ⟨x,w⟩ := minPoint g _ ((ratContinuous f).sub (sectionCont g sub hu))
  have eq : l s = scalar (f.val x - u x) := by
    apply scalarCuts
    intro a
    rw [h,scalarLe,e]
    constructor
    · intro b
      have p := scalarLe.mp (b x)
      linarith
    intro b y
    have r : f.val x - u x ≤ f.val y - u y := w y
    exact scalarLe.mpr (show u y + a ≤ f.val y by linarith)
  rw [e,eq]
  refine ⟨x,(scalarProd _ _).symm,fun y => ?_⟩
  change _ ≤ scalar (f.val y) * _
  rw [scalarProd,scalarLe]
  exact w y

theorem compactNormal (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (hl : l ≠ 0) (cp : ∃ q, IsCompact (normalized D M q)) :
    ∃! u, normal M l u := by
  obtain ⟨u,m,_,h⟩ := leastThreshold g sub hl cp
  have a := normalOfThreshold g sub m h
  exact ⟨u,a,fun _ b => normalUnique b a⟩

end TropicalRR.After026
