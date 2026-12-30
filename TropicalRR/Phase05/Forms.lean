module
public import TropicalRR.Phase05.Compactness
public import TropicalRR.Phase05.FormData
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable {M : Submodule T (X → T)}

theorem tropInj : Function.Injective (tropicalize (X := X)) :=
  fun _ _ h => funext fun x => scalarInj (congrFun h x)

theorem tropLe {v w : X → ℝ} : tropicalize v ≤ tropicalize w ↔ ∀ x, v x ≤ w x :=
  ⟨fun h x => scalarLe.mp (h x),fun h x => scalarLe.mpr (h x)⟩

theorem plusReal (v : X → ℝ) (a : ℝ) :
    scalar a • tropicalize v = tropicalize (fun x => v x + a) := by
  funext x
  change scalar a * scalar (v x) = scalar _
  rw [scalarProd,add_comm]

theorem plusMem {v : X → ℝ} (h : tropicalize v ∈ M) (a : ℝ) :
    tropicalize (fun x => v x + a) ∈ M := by
  rw [← plusReal]
  exact M.smul_mem _ h

theorem minusMem {v : X → ℝ} (h : tropicalize v ∈ M) (a : ℝ) :
    tropicalize (fun x => v x - a) ∈ M := plusMem h (-a)

theorem formMono (l : Dual M) {s t : M} (h : s.val ≤ t.val) : l s ≤ l t := by
  apply MinTropical.add_eq_left_iff.mp
  rw [← map_add,show s+t = s from Subtype.ext (addsIff.mpr h)]

theorem formShift (l : Dual M) {v : X → ℝ} (h : tropicalize v ∈ M) (a : ℝ)
    (k : tropicalize (fun x => v x + a) ∈ M) :
    l ⟨_,k⟩ = scalar a * l ⟨_,h⟩ := by
  have e : (⟨_,k⟩ : M) = scalar a • (⟨_,h⟩ : M) := Subtype.ext (plusReal v a).symm
  rw [e,map_smul,smul_eq_mul]

theorem boundTranslated (l : Dual M) (f g : M) (v w : X → ℝ) (a : ℝ)
    (e : f.val = tropicalize v) (k : g.val = tropicalize w) (b : ∀ x, v x ≤ w x + a) :
    l f ≤ scalar a * l g := by
  rw [← smul_eq_mul,← map_smul]
  apply formMono
  change f.val ≤ scalar a • g.val
  rw [e,k,plusReal]
  exact tropLe.mpr b

variable [MetricSpace X] {D : Divisor X}

theorem tropNe (g : IsMetricGraph X) (v : X → ℝ) : tropicalize v ≠ 0 := by
  obtain ⟨x⟩ := graphPoint g
  exact fun h => scalarNe _ (congrFun h x)

theorem sectionRep (sub : (M : Set (X → T)) ⊆ H0 D) (f : M) (n : f ≠ 0) :
    ∃ u : RationalFunction X, FiniteSection D u ∧ f.val = tropicalize u.val := by
  rcases sub f.property with h|⟨u,a,h⟩
  · exact (n (Subtype.ext h)).elim
  exact ⟨u,a,h.symm⟩

theorem realSection (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    {v : X → ℝ} (h : tropicalize v ∈ M) :
    ∃ f : RationalFunction X, FiniteSection D f ∧ f.val = v := by
  rcases sub h with e|⟨f,a,e⟩
  · exact (tropNe g v e).elim
  exact ⟨f,a,tropInj e⟩

theorem sectionCont (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    {v : X → ℝ} (h : tropicalize v ∈ M) : Continuous v := by
  obtain ⟨f,_,rfl⟩ := realSection g sub h
  exact ratContinuous f

theorem subWitness (sub : (M : Set (X → T)) ⊆ H0 D) (n : M ≠ ⊥) :
    ∃ f : RationalFunction X, FiniteSection D f ∧ tropicalize f.val ∈ M := by
  obtain ⟨s,h,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  obtain ⟨f,a,e⟩ := sectionRep sub ⟨s,h⟩ (fun k => ne (congrArg Subtype.val k))
  exact ⟨f,a,e ▸ h⟩

theorem translates (g : IsMetricGraph X) (u v : RationalFunction X) :
    ∃ a, ∀ x, u.val x ≤ v.val x + a := by
  let _ := compactModel (Classical.choice g)
  let _ := graphPoint g
  obtain ⟨y,_,h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((ratContinuous u).sub (ratContinuous v)).continuousOn
  refine ⟨u.val y - v.val y,fun x => ?_⟩
  have w : u.val x - v.val x ≤ u.val y - v.val y := h (mem_univ x)
  linarith

theorem formLipschitz :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ (D : Divisor X)
    (M : Submodule T (X → T)), (M : Set (X → T)) ⊆ H0 D →
    ∀ l : Dual M, l ≠ 0 →
    (∀ f : M, f ≠ 0 → ∃ a, l f = scalar a) ∧
    (∀ f g : M, ∀ (v w : X → ℝ) (a b ε : ℝ),
      f.val = tropicalize v → g.val = tropicalize w → l f = scalar a → l g = scalar b →
      (∀ x, |v x - w x| ≤ ε) → |a - b| ≤ ε) := by
  intro X _ g D M sub l hl
  constructor
  · intro f n
    rcases scalarCases (l f) with e|e
    · exfalso
      apply hl
      apply LinearMap.ext
      intro t
      by_cases z : t = 0
      · rw [z,map_zero,LinearMap.zero_apply]
      obtain ⟨u,_,hu⟩ := sectionRep sub t z
      obtain ⟨v,_,hv⟩ := sectionRep sub f n
      obtain ⟨a,b⟩ := translates g v u
      have h := boundTranslated l f t _ _ a hv hu b
      rw [e] at h
      have zero : scalar a * l t = 0 := le_antisymm (MinTropical.le_zero _) h
      exact by_contra (fun hn => (multNonzero a).mpr hn zero)
    exact e
  intro f k v w a b ε e d ha hb bound
  have l₁ := boundTranslated l f k _ _ ε e d fun x => by linarith [(abs_le.mp (bound x)).2]
  have l₂ := boundTranslated l k f _ _ ε d e fun x => by linarith [(abs_le.mp (bound x)).1]
  rw [ha,hb,scalarProd,scalarLe] at l₁ l₂
  rw [abs_le]
  constructor <;> linarith

end TropicalRR.After026
