module
public import TropicalRR.Phase05.Level
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open scoped UniformConvergence
variable [MetricSpace X] {D : Divisor X} {M : Submodule T (X → T)} {l : Dual M}

theorem levelCompact (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (hl : l ≠ 0) (cp : ∃ q, IsCompact (normalized D M q)) :
    IsCompact (levelSet l) := by
  obtain ⟨q,compact⟩ := cp
  let _ := isCompact_iff_compactSpace.mp compact
  obtain ⟨r,c,e⟩ := normLevel g sub hl q
  let U := ↥(normalized D M q)
  let H (v : U) := v.val - constU X (r v)
  have cont : Continuous H := continuous_subtype_val.sub (constCont.comp c)
  have eq : levelSet l = range H := by
    ext u
    constructor
    · rintro ⟨m,h⟩
      let f := UniformFun.toFun u
      let a := f q
      have k : center q u ∈ normalized D M q :=
        (normIff g sub).mpr ⟨minusMem m a,sub_self a⟩
      let v : U := ⟨_,k⟩
      have ev : l ⟨_,normMem v⟩ = scalar (-a) := by
        refine (formShift l m (-a) (plusMem m (-a))).trans ?_
        rw [h,mul_one]
      have val : r v = -a := scalarInj ((e v).symm.trans ev)
      refine ⟨v,UniformFun.toFun.injective (funext fun x => ?_)⟩
      change f x - a - r v = f x
      rw [val,sub_neg_eq_add,sub_add_cancel]
    rintro ⟨v,rfl⟩
    exact levelShift (normMem v) (e v)
  rw [eq]
  exact isCompact_range cont

theorem levelExists (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (hl : l ≠ 0) : (levelSet l).Nonempty := by
  have n : ∃ s, l s ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  obtain ⟨s,hs⟩ := n
  have ne : s ≠ 0 := fun a => hs (by rw [a,map_zero])
  obtain ⟨u,_,h⟩ := sectionRep sub s ne
  obtain ⟨a,e⟩ := (formLipschitz g D M sub l hl).1 s ne
  have m : tropicalize u.val ∈ M := h ▸ s.property
  exact ⟨_,levelShift m (l := l) (a := a) (by rw [show (⟨_,m⟩ : M) = s from Subtype.ext h.symm,e])⟩

omit [MetricSpace X] in
theorem realThreshold (l : Dual M) {v : X → ℝ} (hv : tropicalize v ∈ M)
    (lv : l ⟨_,hv⟩ = 1) (s : M) (a : ℝ)
    (h : ∀ x, scalar (v x + a) ≤ s.val x) : scalar a ≤ l s := by
  have w : (scalar a • (⟨_,hv⟩ : M)).val ≤ s.val := by
    change scalar a • tropicalize v ≤ s.val
    rw [plusReal]
    exact h
  have e := formMono l w
  rwa [map_smul,lv,smul_eq_mul,mul_one] at e

theorem leastThreshold (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (hl : l ≠ 0) (cp : ∃ q, IsCompact (normalized D M q)) :
    ∃ u : X → ℝ, ∃ m : tropicalize u ∈ M, l ⟨_,m⟩ = 1 ∧
      ∀ s : M, ∀ a : ℝ, scalar a ≤ l s ↔ ∀ x, scalar (u x + a) ≤ s.val x := by
  obtain ⟨v,⟨m,h⟩,least⟩ := leastLevel (levelExists g sub hl) (levelCompact g sub hl cp)
  refine ⟨_,m,h,fun s a => ⟨?_,realThreshold l m h s a⟩⟩
  intro b x
  by_cases z : s = 0
  · rw [z]; exact MinTropical.le_zero _
  obtain ⟨f,_,e⟩ := sectionRep sub s z
  obtain ⟨k,q⟩ := (formLipschitz g D M sub l hl).1 s z
  have pm : tropicalize f.val ∈ M := e ▸ s.property
  have e' : (⟨_,pm⟩ : M) = s := Subtype.ext e.symm
  have v' := least _ (levelShift pm (l := l) (a := k) (by rw [e',q])) x
  change UniformFun.toFun v x ≤ f.val x - k at v'
  rw [q,scalarLe] at b
  rw [e]
  exact scalarLe.mpr (by linarith)

end TropicalRR.After026
