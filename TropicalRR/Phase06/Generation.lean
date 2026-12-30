module
public import TropicalRR.Phase06.Extremal

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

theorem markedGeneration :
  ∀ {Z : Type u} [MetricSpace Z] (g : IsMetricGraph Z) (c : Chart Z), UnitInterval c →
    let p := point c.src
    let C := canonical g - p
    let D := canonical g - (p+p)
    ∃ (z : Z → ℝ) (R : Submodule T (Z → T)),
      (∀ t ∈ c.dom, z (c.run t) = t) ∧
      Submodule.span T ({pointClass C c.src,pointClass C c.dst} : Set (H1 C)) = ⊤ ∧
      (↑R : Set (Z → T)) = H0 (canonical g-D) ∧
      canonical g-D = p+p ∧
      Submodule.span T ({tropicalize (fun _ => 0),tropicalize z,
        tropicalize (fun x => 2 * z x)} : Set (Z → T)) = R ∧
      (∀ s ∈ c.dom, ∀ {I : Type v} [Fintype I] (a : I → T) (x : I → Z),
        pointClass D (c.run s) = ∑ i, a i • pointClass D (x i) →
          ∃ i, x i = c.run s ∧ a i = scalar 0) ∧
      (∀ x : Z, pointClass D x ∉ Submodule.span T (pointClass D '' ({x} : Set Z)ᶜ)) ∧
      ¬ (⊤ : Submodule T (H1 D)).FG ∧ ¬ Module.Finite T (H1 D) := by
  intro Z _ g c h p C D
  obtain ⟨z,v,m⟩ := coordSection g h
  have q := pointOutside g h v m
  have b : ¬ (⊤ : Submodule T (H1 D)).FG := noFiniteSpan h q
  have eq : canonical g - D = p+p := sub_sub_cancel _ _
  refine ⟨z,_,v,endpointSpan g h,?_,eq,rfl,compulsoryTerm g h v m,q,b,?_⟩
  · rw [eq]
    exact doubleSpan g h v m
  intro i
  exact b Module.Finite.fg_top

theorem generationExample :
  ∃ (c : Chart (Icc (0 : ℝ) 1)) (g : IsMetricGraph (Icc (0 : ℝ) 1)), UnitInterval c ∧
    (∀ t ∈ c.dom, (c.run t).val = t) ∧
    let p := point c.src
    let C := canonical g - p
    let D := canonical g - (p+p)
    ∃ (z : (Icc (0 : ℝ) 1) → ℝ) (R : Submodule T ((Icc (0 : ℝ) 1) → T)),
      (∀ t ∈ c.dom, z (c.run t) = t) ∧
      Submodule.span T ({pointClass C c.src,pointClass C c.dst} : Set (H1 C)) = ⊤ ∧
      (↑R : Set ((Icc (0 : ℝ) 1) → T)) = H0 (canonical g-D) ∧
      canonical g-D = p+p ∧
      Submodule.span T ({tropicalize (fun _ => 0),tropicalize z,
        tropicalize (fun x => 2 * z x)} : Set ((Icc (0 : ℝ) 1) → T)) = R ∧
      (∀ s ∈ c.dom, ∀ {I : Type v} [Fintype I] (a : I → T) (x : I → (Icc (0 : ℝ) 1)),
        pointClass D (c.run s) = ∑ i, a i • pointClass D (x i) →
          ∃ i, x i = c.run s ∧ a i = scalar 0) ∧
      (∀ x : (Icc (0 : ℝ) 1), pointClass D x ∉ Submodule.span T (pointClass D '' ({x} : Set (Icc (0 : ℝ) 1))ᶜ)) ∧
      ¬ (⊤ : Submodule T (H1 D)).FG ∧ ¬ Module.Finite T (H1 D) := by
  obtain ⟨c,g,h,v,_⟩ := intervalInstance
  exact ⟨c,g,h,v,markedGeneration.{0,v} g c h⟩

end TropicalRR.After036
