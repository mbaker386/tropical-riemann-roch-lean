module
public import TropicalRR.Proofs.Geometry.Separation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable [MetricSpace X] {A : Atlas X}

theorem lipIff {f : X → ℝ} : LipschitzWith 1 f ↔ ∀ x y, |f x - f y| ≤ dist x y := by
  simp [lipschitzWith_iff_dist_le_mul,Real.dist_eq]

omit [MetricSpace X] in
theorem dcDiff (h : Linked A) (p x y : X) :
    |A.chainDist x p - A.chainDist y p| ≤ A.chainDist x y := by
  rw [abs_le]
  constructor
  · linarith [dcTri h y x p,dcComm h x y]
  linarith [dcTri h x y p]

/-- The converse needs connectivity of the cost sets, including on a raw loop atlas. -/
theorem characterize (h : Linked A) : A.MetricByChains ↔ A.LipTest := by
  constructor
  · intro m f
    have E (x y : X) : dist x y = A.chainDist x y := (m x y).2.unique (glb h x y)
    rw [lipIff,dcLip h]
    simp only [E]
  intro test x y
  have edge : A.EdgeLip (fun z => dist z y) := (test _).mp (LipschitzWith.dist_left y)
  have bound := (dcLip h _).mp edge x y
  have other : LipschitzWith 1 (fun z => A.chainDist z y) :=
    (test _).mpr ((dcLip h _).mpr (dcDiff h y))
  have E : dist x y = A.chainDist x y := le_antisymm
    (by simpa only [dist_self,sub_zero,abs_of_nonneg dist_nonneg] using bound)
    (by simpa only [dcSelf h,sub_zero,abs_of_nonneg (dcNonneg h x y)] using lipIff.mp other x y)
  exact ⟨h x y,E.symm ▸ glb h x y⟩

theorem modelTest (M : Model X) : M.LipTest :=
  (characterize (linked M.toCells)).mp M.pathMetric

theorem distEdge (M : Model X) (p : X) : M.EdgeLip (fun x => dist p x) :=
  (modelTest M _).mp (LipschitzWith.dist_right p)

theorem stepDist (M : Model X) (e : M.Edge) {s t : ℝ}
    (hs : s ∈ (M.edge e).dom) (ht : t ∈ (M.edge e).dom) :
    dist ((M.edge e).run s) ((M.edge e).run t) ≤ |s-t| := by
  rw [abs_sub_comm]
  exact (M.pathMetric _ _).2.1 (move e hs ht)

theorem chartLip (M : Model X) (e : M.Edge) :
    LipschitzOnWith 1 (M.edge e).run (M.edge e).dom := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  simpa [Real.dist_eq] using stepDist M e hs ht

end Geo
open Geo

theorem lipschitzCharacterization :
  ∀ {X : Type u} [MetricSpace X] (C : Cells X),
    C.MetricByChains ↔ C.LipTest := by
  intro X _ C
  exact characterize (linked C)

end TropicalRR
