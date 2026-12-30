module
public import TropicalRR.Phase06.DoubleChips
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {c : Chart X} {z : X → ℝ}

theorem finiteAttainer {I : Type v} [Fintype I] (v : I → T) {s : ℝ}
    (e : scalar s = ∑ i, v i) : ∃ i, scalar s = v i := by
  by_contra! a
  apply ((strictFinite Finset.univ v (scalarNe s)).mpr ?_).ne e
  exact fun i hi => lt_of_le_of_ne (e.le.trans (sumBelow _ v hi)) (a i)

theorem compulsoryTerm (g : IsMetricGraph X) (h : UnitInterval c)
    (v : ∀ t ∈ c.dom, z (c.run t) = t) (m : tropicalize z ∈ H0 (point c.src)) :
    let p := point c.src
    let D := canonical g - (p+p)
    ∀ s ∈ c.dom, ∀ {I : Type v} [Fintype I] (a : I → T) (x : I → X),
      pointClass D (c.run s) = ∑ i, a i • pointClass D (x i) →
        ∃ i, x i = c.run s ∧ a i = scalar 0 := by
  intro p D s hs I _ a x e
  have pair (f : X → ℝ) (q : tropicalize f ∈ H0 (p+p)) :
      scalar (f (c.run s)) = ∑ i, a i * scalar (f (x i)) := by
    obtain ⟨L,w⟩ := sectionFunctional g q
    have k := congrArg L e
    have r (y) : L (pointClass D y) = scalar (f y) := w y
    simpa only [map_sum,map_smul,smul_eq_mul,r] using k
  obtain ⟨l,b,r⟩ := threeProfiles g m
  have u := pair _ l
  have w := pair _ b
  have y := pair _ r
  simp only [v _ hs] at w y
  obtain ⟨i,k⟩ := finiteAttainer _ w
  have hi := Finset.mem_univ i
  have h₀ := u.le.trans (sumBelow _ _ hi)
  have h₂ := y.le.trans (sumBelow _ _ hi)
  obtain ⟨t,ht,xt⟩ := coverInterval h (x i)
  rcases scalarCases (a i) with f|⟨d,f⟩
  · rw [f,zero_mul] at k
    exact (scalarNe _ k).elim
  rw [f,scalarProd,← xt,v _ ht] at k
  rw [f,scalarProd,scalarLe] at h₀ h₂
  rw [← xt,v _ ht] at h₂
  have u' := scalarInj k
  exact ⟨i,xt.symm.trans (congrArg c.run (by linarith)),f.trans (congrArg scalar (by linarith))⟩

theorem pointOutside (g : IsMetricGraph X) (h : UnitInterval c)
    (v : ∀ t ∈ c.dom, z (c.run t) = t) (m : tropicalize z ∈ H0 (point c.src)) :
    let p := point c.src
    let D := canonical g - (p+p)
    ∀ x : X, pointClass D x ∉ Submodule.span T (pointClass D '' ({x} : Set X)ᶜ) := by
  intro p D x
  obtain ⟨s,hs,rfl⟩ := coverInterval h x
  intro bad
  obtain ⟨a,u,w⟩ := (Finsupp.mem_span_image_iff_linearCombination T).mp bad
  have eq : pointClass D (c.run s) = ∑ i : a.support, a i.val • pointClass D i.val := by
    rw [← w,Finsupp.linearCombination_apply,Finsupp.sum]
    exact (Finset.sum_attach a.support (fun i => a i • pointClass D i)).symm
  obtain ⟨i,k,_⟩ := compulsoryTerm g h v m s hs (I := a.support) (fun i => a i.val)
    (fun i => i.val) eq
  exact (Finsupp.mem_supported T a).mp u i.property k

end TropicalRR.After036
