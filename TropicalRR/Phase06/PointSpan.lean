module
public import TropicalRR.Phase06.Contributors
public import TropicalRR.Phase06.UnitSamples
public import TropicalRR.Phase05.SeriesData

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {c : Chart X}

theorem pointSupport (D : Divisor X) (w : H1 D) :
    ∃ A : Finset X, w ∈ Submodule.span T (pointClass D '' (A : Set X)) := by
  obtain ⟨q,rfl⟩ := hasRepresentative (separation (Q D)) w
  obtain ⟨a,rfl⟩ := hasRepresentative (starCon D) q
  refine ⟨a.support,(Finsupp.mem_span_image_iff_linearCombination T).mpr
    ⟨a,(Finsupp.mem_supported T a).mpr (by exact subset_rfl),?_⟩⟩
  have eq : (projection (separation (Q D))).comp (projection (starCon D)) =
      extend (pointClass D) := by
    apply freeExt
    intro x
    rw [genValue]
    rfl
  exact (LinearMap.congr_fun eq a).symm

theorem endpointSpan (g : IsMetricGraph X) (h : UnitInterval c) :
    let C := canonical g - point c.src
    Submodule.span T ({pointClass C c.src,pointClass C c.dst} : Set (H1 C)) = ⊤ := by
  intro C
  let R := Submodule.span T ({pointClass C c.src,pointClass C c.dst} : Set (H1 C))
  have a : pointClass C c.src ∈ R := Submodule.subset_span (by simp)
  have b : pointClass C c.dst ∈ R := Submodule.subset_span (by simp)
  apply top_unique
  intro w _
  obtain ⟨A,m⟩ := pointSupport C w
  suffices Submodule.span T (pointClass C '' (A : Set X)) ≤ R from this m
  apply Submodule.span_le.mpr
  rintro _ ⟨x,_,rfl⟩
  obtain ⟨s,p,rfl⟩ := coverInterval h x
  rcases splitDom p with rfl|rfl|q
  · exact a
  · exact b
  change pointClass _ _ ∈ R
  rw [classInterpolation g h (zeroDom c) p (lenDom c) q.1 q.2]
  exact R.add_mem (R.smul_mem _ a) b

theorem noFiniteSpan (h : UnitInterval c) {D : Divisor X}
    (e : ∀ x : X, pointClass D x ∉ Submodule.span T (pointClass D '' ({x} : Set X)ᶜ)) :
    ¬ (⊤ : Submodule T (H1 D)).FG := by
  rintro ⟨A,w⟩
  choose f p using pointSupport D
  obtain ⟨s,_,u⟩ := awayParameter h (A.biUnion f) le_rfl le_rfl c.pos
  apply e (c.run s)
  have l : Submodule.span T (A : Set (H1 D)) ≤
      Submodule.span T (pointClass D '' ({c.run s} : Set X)ᶜ) := by
    apply Submodule.span_le.mpr
    intro x hx
    refine Submodule.span_mono (image_mono ?_) (p x)
    intro y hy
    change y ≠ c.run s
    rintro rfl
    exact u (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩)
  exact l (by rw [w]; trivial)

end TropicalRR.After036
