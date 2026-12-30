module
public import TropicalRR.Next.Prefix
public import TropicalRR.Next.HeightOrder
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open Filter Topology
variable [MetricSpace X] {M N : Model X} (C : CutData M N) (D : Divisor X)

theorem boundMean (t : N.Height) (e : M.Edge) :
    (∃ i, adjustedCeil C D t e i ≤ ⌈meanSlope C D t e⌉) ∧
    (∃ j, ⌈meanSlope C D t e⌉ ≤ adjustedCeil C D t e j) := by
  obtain ⟨i,_,l⟩ := Finset.exists_min_image Finset.univ (adjusted C D t e) Finset.univ_nonempty
  obtain ⟨j,_,r⟩ := Finset.exists_max_image Finset.univ (adjusted C D t e) Finset.univ_nonempty
  refine ⟨⟨i,Int.ceil_mono ?_⟩,j,Int.ceil_mono ?_⟩
  · apply le_of_mul_le_mul_left _ (M.edge e).pos
    rw [← weighted,← spanSum C e,Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (l k hk) (spanPos C e k).le
  apply le_of_mul_le_mul_left _ (M.edge e).pos
  rw [← weighted,← spanSum C e,Finset.sum_mul]
  exact Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (r k hk) (spanPos C e k).le

theorem meanShift (t d : N.Height) (e : M.Edge) (r : ℝ) :
    meanSlope C D (fun i => t i + r * d i) e =
      meanSlope C D t e + r * slope M (restrictHeight C.keeps d) e := by
  unfold meanSlope slope
  change (t (oldNode C (M.finish e)) + r * d (oldNode C (M.finish e)) -
    (t (oldNode C (M.start e)) + r * d (oldNode C (M.start e))) - _) / _ =
    _ + r * ((d (oldNode C (M.finish e)) - d (oldNode C (M.start e))) / _)
  ring

theorem genericStable {t : N.Height} (g : Generic N t) :
    {x | Generic N x ∧ b N D x = b N D t} ∈ 𝓝 t := by
  apply (ceilingNear t).mono
  intro x h
  have pair (e : N.Edge) := ceilPair (g e)
  have q : Generic N x := by
    intro e m w
    have a := h e
    rw [w,Int.ceil_intCast,← Int.cast_neg,Int.ceil_intCast] at a
    have k := pair e
    omega
  refine ⟨q,?_⟩
  have z (e : N.Edge) : ⌈slope N x e⌉ = ⌈slope N t e⌉ := by
    have a := h e
    have k := pair e
    have j := ceilPair (q e)
    omega
  apply onVerts (M := N) (liftSupport _) (liftSupport _)
  intro v
  change b N D x v.val = b N D t v.val
  rw [defectAt,defectAt,genericSum g,genericSum q]
  simp only [edgeEnds,z]

theorem moveEndpoints {t : N.Height} (g : Generic N t) :
    ∃ y, Generic N y ∧ b N D y = b N D t ∧
      (∀ e i, y (cutNode C e i) = t (cutNode C e i)) ∧
      ∀ e, ∀ m : ℤ, meanSlope C D y e ≠ m := by
  obtain ⟨k,a⟩ := different M.Vertex
  let d : N.Height := fun v => if h : v.val ∈ M.verts then k ⟨_,h⟩ else 0
  have eq : restrictHeight (M := M) C.keeps d = k := by
    funext v
    exact dite_eq_left v.property
  obtain ⟨r,⟨u,s⟩,w⟩ := avoidNear t d (genericStable D g) (meanSlope C D t) (slope M k) (slopeNe a)
  refine ⟨_,u,s,?_,?_⟩
  · intro e i
    simp [d,jointOff C e i]
  intro e
  rw [meanShift,eq]
  exact w e

end TropicalRR.Next
