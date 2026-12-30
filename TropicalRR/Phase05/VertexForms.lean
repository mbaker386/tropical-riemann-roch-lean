module
public import TropicalRR.Phase05.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo TropicalRR.Interval I01
variable [MetricSpace X] {D : Divisor X} {R : Submodule T (X → T)}

theorem supportBound (M : Model X) (d : Supports M D) {u : X → ℝ}
    {m : M.Edge → ℤ} (a : AffineOnModel M u m) (f : RationalFunction X)
    (h : FiniteSection D f) (b : ℝ) (w : ∀ v : M.Vertex, u v.val + b ≤ f.val v.val) :
    ∀ x, u x + b ≤ f.val x := by
  intro x
  obtain ⟨e,t,ht,rfl⟩ := allArcs M.connected M.cover x
  let c := M.edge e
  have extn : ConcaveExtension c.len (f.val c.src) (f.val c.dst) (f.val ∘ c.run) :=
    ⟨rfl,rfl,onEdge M f e,(onOpenEdge D M e (openDisjoint M d e) f).mp (fun x _ => h x)⟩
  have A : u c.src + b ≤ f.val c.src := w (M.start e)
  have B : u (c.run c.len) + b ≤ f.val c.dst := w (M.finish e)
  have ua : u (c.run c.len) = u c.src + m e * c.len := a e _ (lenDom _)
  let s := secant c.len (f.val c.src) (f.val c.dst)
  have endval : s * c.len = f.val c.dst - f.val c.src := secant_mul c.pos
  rw [a e t ht]
  refine le_trans ?_ (chord c.pos extn ht)
  change u c.src + (m e:ℝ)*t + b ≤ f.val c.src + s*t
  rcases le_total (m e:ℝ) s with k|k
  · linarith [mul_le_mul_of_nonneg_right k ht.1]
  have ht' : t ≤ c.len := ht.2
  linarith [mul_le_mul_of_nonneg_right k (sub_nonneg.mpr ht')]

theorem vertexNormal (g : IsMetricGraph X) (sub : (R : Set (X → T)) ⊆ H0 D)
    {u : X → ℝ} (m : tropicalize u ∈ R) :
    ∃ l : Dual R, (l ≠ 0 ∧ normal R l u) ∧
      ∃ c : Free X, extend (evaluation R) c = l := by
  obtain ⟨r,_,er⟩ := realSection g sub m
  obtain ⟨M,k,A⟩ := (show IsRational u from er ▸ r.property)
  obtain ⟨N,_,_,⟨C⟩,d,_⟩ := supportingRefinement M D 0 0
  obtain ⟨j,J,_⟩ := refineAffine C A
  let p (v : N.Vertex) := v.val
  let a := u ∘ p
  let _ : Nonempty N.Vertex := ⟨N.start ⟨0,N.nonempty⟩⟩
  refine ⟨sampleForm R p a,⟨sampleNonzero _ _ m,normalOfThreshold g sub m ?_⟩,
    sampleInSpan R p a⟩
  intro s b
  rw [sampleThreshold]
  refine ⟨?_,fun w v => w (p v)⟩
  intro w x
  by_cases n : s = 0
  · rw [n]; exact MinTropical.le_zero _
  obtain ⟨f,h,e⟩ := sectionRep sub s n
  rw [e] at w ⊢
  exact scalarLe.mpr (supportBound N d J f h b (fun v => scalarLe.mp (w v)) x)

theorem fullCompact (g : IsMetricGraph X) (D : Divisor X) :
    ∃ q, IsCompact (normalized D (H0 D) q) := by
  obtain ⟨q⟩ := graphPoint g
  exact ⟨q,(compactness g D).2.1 q⟩

theorem normalForm :
  ∀ {Y : Type u} [MetricSpace Y], IsMetricGraph Y →
    ∀ D : Divisor Y, ¬EmptySystem D → ∀ R : Submodule T (Y → T),
    (↑R : Set (Y → T)) = H0 D →
      (∀ l : Dual R, l ≠ 0 → ∃! u, normal R l u) ∧
      (∀ u, tropicalize u ∈ R → ∃! l : Dual R, l ≠ 0 ∧ normal R l u) ∧
      (∀ l : Dual R, ∃ c : Free Y, extend (evaluation R) c = l) := by
  intro X _ g D _ R car
  have cp : ∃ q, IsCompact (normalized D R q) := by rw [car]; exact fullCompact g D
  have sub := car.subset
  refine ⟨fun _ n => compactNormal g sub n cp,?_,?_⟩
  · intro u h
    obtain ⟨l,z,_⟩ := vertexNormal g sub h
    exact ⟨l,z,fun _ w => formUnique w.2 z.2⟩
  intro l
  by_cases n : l = 0
  · exact ⟨0,by rw [map_zero,n]⟩
  obtain ⟨u,h,_⟩ := compactNormal g sub n cp
  obtain ⟨k,w,c,e⟩ := vertexNormal g sub h.1
  exact ⟨c,e.trans (formUnique w.2 h)⟩

end TropicalRR.After026
