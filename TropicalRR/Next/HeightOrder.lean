module
public import TropicalRR.Next.Perturb
public import TropicalRR.Proofs.Covers
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open Filter Topology
variable [MetricSpace X] {M : Model X} {x y : M.Height} {v : M.Vertex}

def endTerm (M : Model X) (t : M.Height) (v : M.Vertex) (e : M.Edge) : ℤ :=
  (if M.start e = v then ⌈slope M t e⌉ else 0) +
  (if M.finish e = v then ⌈-slope M t e⌉ else 0)

theorem termMono (h : ∀ w, x v - y v ≤ x w - y w) (e : M.Edge) :
    endTerm M y v e ≤ endTerm M x v e := by
  unfold endTerm
  apply add_le_add
  · split
    · rename_i k
      apply Int.ceil_mono
      apply div_le_div_of_nonneg_right _ (M.edge e).pos.le
      rw [k]
      linarith [h (M.finish e)]
    exact le_rfl
  split
  · rename_i k
    apply Int.ceil_mono
    apply neg_le_neg
    apply div_le_div_of_nonneg_right _ (M.edge e).pos.le
    rw [k]
    linarith [h (M.start e)]
  exact le_rfl

theorem fixedTerm (h : y ≤ x) (e : y v = x v) (j : M.Edge) :
    endTerm M y v j ≤ endTerm M x v j :=
  termMono (fun w => by rw [e,sub_self]; exact sub_nonneg.mpr (h w)) j

theorem minCompare (D : Divisor X) (h : ∀ w, x v - y v ≤ x w - y w) :
    b M D x v.val ≤ b M D y v.val := by
  rw [defectAt,defectAt]
  exact sub_le_sub_left (Finset.sum_le_sum (fun i _ => termMono h i)) _

theorem ceilingNear (x : M.Height) :
    ∀ᶠ y in 𝓝 x, ∀ e, ⌈slope M x e⌉ ≤ ⌈slope M y e⌉ ∧
                         ⌈-slope M x e⌉ ≤ ⌈-slope M y e⌉ := by
  apply eventually_all.mpr
  intro e
  have s : Continuous (fun t => slope M t e) :=
    ((show Continuous (fun t : M.Height => t (M.finish e)) from continuous_apply _).sub
      (continuous_apply (M.start e))).div_const (M.edge e).len
  have aux (f : M.Height → ℝ) (c : Continuous f) :
      ∀ᶠ y in 𝓝 x, ⌈f x⌉ ≤ ⌈f y⌉ :=
    ((c.tendsto x).eventually_const_lt
      (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))).mono (fun _ h => ceilLower h)
  exact (aux _ s).and (aux _ s.neg)

theorem sumMono {x y : M.Height} (h : ∀ e, ⌈slope M x e⌉ ≤ ⌈slope M y e⌉ ∧
    ⌈-slope M x e⌉ ≤ ⌈-slope M y e⌉) (v : M.Vertex) :
    ceilingSum M x v ≤ ceilingSum M y v := by
  apply Finset.sum_le_sum
  intro e _
  exact add_le_add (by split <;> first | exact (h e).1 | exact le_rfl)
    (by split <;> first | exact (h e).2 | exact le_rfl)

def failsAt (M : Model X) (D : Divisor X) (v : M.Vertex) : Set M.Height :=
  {t | D v.val < ceilingSum M t v}

theorem failsIff (D : Divisor X) :
    x ∈ failsAt M D v ↔ b M D x v.val ≤ 0 := by
  rw [defectAt]
  change D v.val < ceilingSum M x v ↔ _
  omega

theorem failsOpen (D : Divisor X) (v : M.Vertex) : IsOpen (failsAt M D v) :=
  isOpen_iff_mem_nhds.mpr fun x h => (ceilingNear x).mono fun _ k =>
    lt_of_lt_of_le h (sumMono k v)

theorem failsUp (M : Model X) (D : Divisor X) (v : M.Vertex) (x y : M.Height)
    (a : x ∈ failsAt M D v) (h : x ≤ y) (e : x v = y v) : y ∈ failsAt M D v :=
  lt_of_lt_of_le a (Finset.sum_le_sum fun i _ => fixedTerm h e i)

theorem slopeAlong (x d : M.Height) (e : M.Edge) (r : ℝ) :
    slope M (fun i => x i + r * d i) e = slope M x e + r * slope M d e := by
  unfold slope
  ring

theorem slopeNe {d : M.Height} (a : Function.Injective d) (e : M.Edge) : slope M d e ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr fun h => endsNe M.toCells e (congrArg Subtype.val (a h).symm))
    (M.edge e).pos.ne'

/-- Preserve a neighborhood while avoiding finitely many integral values. -/
theorem avoidNear {I : Type v} [Fintype I] (x d : M.Height) {U : Set M.Height}
    (u : U ∈ 𝓝 x) (a k : I → ℝ) (h : ∀ i, k i ≠ 0) :
    ∃ r : ℝ, (fun j => x j + r * d j) ∈ U ∧ ∀ i, ∀ n : ℤ, a i + r * k i ≠ n := by
  let f := fun r : ℝ => fun j => x j + r * d j
  have c : Continuous f :=
    continuous_pi fun j => continuous_const.add (continuous_id.mul continuous_const)
  have e : f 0 = x := by ext; simp [f]
  have t : Tendsto f (𝓝 0) (𝓝 x) := e ▸ c.tendsto 0
  obtain ⟨l,r,⟨lp,p⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp (t u)
  obtain ⟨s,q,b,g⟩ := perturb a k r p
  exact ⟨s,w ⟨lp.trans q,b⟩,fun i => (g i).2.2.2 (h i)⟩

theorem genericNear (x : M.Height) {U : Set M.Height} (u : U ∈ 𝓝 x) :
    ∃ y ∈ U, Generic M y := by
  obtain ⟨d,a⟩ := different M.Vertex
  obtain ⟨r,b,w⟩ := avoidNear x d u (slope M x) (slope M d) (slopeNe a)
  refine ⟨_,b,fun e => ?_⟩
  rw [slopeAlong]
  exact w e

end TropicalRR.Next
