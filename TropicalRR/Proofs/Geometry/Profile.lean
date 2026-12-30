module
public import TropicalRR.Proofs.Geometry.Metric
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable [MetricSpace X] (M : Model X) (e : M.Edge)

theorem lowerTest {h : X → ℝ} (H : M.EdgeLip h) (x y : X) :
    h x - h y ≤ dist x y :=
  (le_abs_self _).trans (lipIff.mp ((modelTest M h).mpr H) x y)

theorem endBound : dist (M.edge e).src (M.edge e).dst ≤ (M.edge e).len := by
  simpa only [Chart.src,Chart.dst,zero_sub,abs_neg,abs_of_pos (M.edge e).pos] using
    stepDist M e (zeroDom _) (lenDom _)

theorem profile (p : X) (hp : p ∉ (M.edge e).openArc) {s : ℝ}
    (hs : s ∈ (M.edge e).dom) :
    dist p ((M.edge e).run s) =
      min (dist p (M.edge e).src + s) (dist p (M.edge e).dst + (M.edge e).len - s) := by
  let c := M.edge e
  let g (u : ℝ) := min (dist p c.src + u) (dist p c.dst + c.len - u)
  have l : g 0 = dist p c.src := by
    simp only [g,add_zero,sub_zero]
    exact min_eq_left ((dist_triangle p c.dst c.src).trans (add_le_add le_rfl
      ((dist_comm _ _).le.trans (endBound M e))))
  have r : g c.len = dist p c.dst := by
    simp only [g,add_sub_cancel_right]
    exact min_eq_right ((dist_triangle p c.src c.dst).trans (add_le_add le_rfl (endBound M e)))
  have lip : ∀ u ∈ c.dom, ∀ v ∈ c.dom, |g u - g v| ≤ |u-v| := by
    intro u _ v _
    apply minBound
    · rw [add_sub_add_left_eq_sub]
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
  obtain ⟨h,liph,out,eq⟩ := modifyEdge M.toCells e (distEdge M p) g l r lip
  apply le_antisymm
  · have d : dist c.src (c.run s) ≤ s := by
      simpa only [Chart.src,zero_sub,abs_neg,abs_of_nonneg hs.1] using
        stepDist M e (zeroDom _) hs
    have d' : dist c.dst (c.run s) ≤ c.len - s := by
      simpa only [Chart.dst,abs_of_nonneg (sub_nonneg.mpr hs.2)] using
        stepDist M e (lenDom _) hs
    apply le_min
    · exact (dist_triangle p c.src _).trans (add_le_add le_rfl d)
    rw [add_sub_assoc]
    exact (dist_triangle p c.dst _).trans (add_le_add le_rfl d')
  have b := lowerTest M liph (c.run s) p
  rw [eq _ hs,out p hp,dist_self,sub_zero,dist_comm] at b
  exact b

theorem halfExact {s t : ℝ} (hs : s ∈ (M.edge e).dom) (ht : t ∈ (M.edge e).dom)
    (small : |s-t| ≤ (M.edge e).len/2) :
    dist ((M.edge e).run s) ((M.edge e).run t) = |s-t| := by
  let c := M.edge e
  let g (u : ℝ) := min |u-s| (c.len - |u-s|)
  have r : g c.len = g 0 := by
    simp only [g,c,zero_sub,abs_neg,abs_of_nonneg hs.1,abs_of_nonneg (sub_nonneg.mpr hs.2),
      sub_sub_cancel,min_comm]
  have lip : ∀ u ∈ c.dom, ∀ v ∈ c.dom, |g u - g v| ≤ |u-v| := by
    intro u _ v _
    apply minBound (absBound u v s)
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact absBound u v s
  obtain ⟨h,H,_,eq⟩ := modifyEdge M.toCells e (constEdge _ (g 0)) g rfl r lip
  refine le_antisymm (stepDist M e hs ht) ?_
  have b := lowerTest M H (c.run t) (c.run s)
  have gs : g s = 0 := by simp [g,c.pos.le]
  have gt : g t = |s-t| := by
    unfold g
    rw [abs_sub_comm t s,min_eq_left]
    change |s-t| ≤ c.len / 2 at small
    linarith
  rwa [eq _ ht,eq _ hs,gs,gt,sub_zero,dist_comm] at b

theorem srcOutside : (M.edge e).src ∉ (M.edge e).openArc := by
  rintro ⟨s,hs,h⟩
  exact notVertex _ _ hs (h.symm ▸ M.left_mem e)

theorem dstOutside : (M.edge e).dst ∉ (M.edge e).openArc := by
  rintro ⟨s,hs,h⟩
  exact notVertex _ _ hs (h.symm ▸ M.right_mem e)

theorem coords {s : ℝ} (hs : s ∈ (M.edge e).dom) :
    let c := M.edge e
    let x := c.run s
    (dist c.src x = dist c.dst x ↔ s = c.len/2) ∧
    s = if dist c.src x ≤ dist c.dst x then dist c.src x else c.len - dist c.dst x := by
  dsimp only
  rw [profile M e _ (srcOutside M e) hs,profile M e _ (dstOutside M e) hs,
      dist_self,dist_self,zero_add,zero_add,dist_comm (M.edge e).dst]
  have d := dist_pos.mpr (endsNe M.toCells e)
  constructor
  · constructor
    · intro h
      rcases min_choice s (dist (M.edge e).src (M.edge e).dst + (M.edge e).len - s) with a|a <;>
        rcases min_choice (dist (M.edge e).src (M.edge e).dst + s) ((M.edge e).len - s) with b|b <;>
        linarith
    intro h
    rw [min_eq_left (by linarith),min_eq_right (by linarith)]
    linarith
  split_ifs with h
  · symm
    apply min_eq_left
    by_contra! no
    rw [min_eq_right no.le] at h
    have q := h.trans (min_le_right _ _)
    linarith
  rw [min_eq_right]
  · rw [sub_sub_cancel]
  by_contra! no
  rw [min_eq_left no.le] at h
  exact h ((min_le_left _ _).trans (by linarith))

end Geo
end TropicalRR
