module
public import TropicalRR.Phase05.Forms
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Filter
open scoped Topology UniformConvergence
variable {M : Submodule T (X → T)} {l : Dual M}

def levelSet (l : Dual M) : Set (X →ᵤ ℝ) :=
  {w | ∃ h : tropicalize (UniformFun.toFun w) ∈ M, l ⟨_,h⟩ = 1}

theorem levelShift {v : X → ℝ} {a : ℝ} (m : tropicalize v ∈ M) (e : l ⟨_,m⟩ = scalar a) :
    UniformFun.ofFun (fun x => v x - a) ∈ levelSet l := by
  refine ⟨minusMem m a,?_⟩
  refine (formShift l m (-a) (plusMem m (-a))).trans ?_
  rw [e,scalarProd,neg_add_cancel,scalarZero]

theorem levelMin (u v : ↥(levelSet l)) :
    ∃ w : ↥(levelSet l), ∀ x, UniformFun.toFun w.val x ≤ UniformFun.toFun u.val x ∧
      UniformFun.toFun w.val x ≤ UniformFun.toFun v.val x := by
  obtain ⟨a,ha⟩ := u.property
  obtain ⟨b,hb⟩ := v.property
  let m := fun x => min (UniformFun.toFun u.val x) (UniformFun.toFun v.val x)
  have eq : tropicalize m = tropicalize (UniformFun.toFun u.val) + tropicalize (UniformFun.toFun v.val) :=
    funext fun _ => (scalarSum _ _).symm
  have mem : tropicalize m ∈ M := eq.symm ▸ M.add_mem a b
  have h : (⟨_,mem⟩ : M) = (⟨_,a⟩ : M) + ⟨_,b⟩ := Subtype.ext eq
  refine ⟨⟨UniformFun.ofFun m,mem,?_⟩,fun x => ⟨min_le_left _ _,min_le_right _ _⟩⟩
  change l ⟨_,mem⟩ = _
  rw [h,map_add,ha,hb,MinTropical.add_self]

theorem leastLevel (n : (levelSet l).Nonempty) (c : IsCompact (levelSet l)) :
    ∃ w ∈ levelSet l, ∀ z ∈ levelSet l, ∀ x, UniformFun.toFun w x ≤ UniformFun.toFun z x := by
  let _ : Nonempty ↥(levelSet l) := n.to_subtype
  let L (v : ↥(levelSet l)) := levelSet l ∩
    {w | ∀ x, UniformFun.toFun w x ≤ UniformFun.toFun v.val x}
  have ne (v) : (L v).Nonempty := ⟨v.val,v.property,fun _ => le_rfl⟩
  have cp (v) : IsCompact (L v) :=
    c.inter_right (closedAll (fun x => isClosed_le (valueContinuous x) continuous_const))
  have dir : Directed (· ⊇ ·) L := by
    intro u v
    obtain ⟨w,a⟩ := levelMin u v
    exact ⟨w,fun _ h => ⟨h.1,fun x => (h.2 x).trans (a x).1⟩,
      fun _ h => ⟨h.1,fun x => (h.2 x).trans (a x).2⟩⟩
  obtain ⟨w,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    L dir ne cp (fun v => (cp v).isClosed)
  exact ⟨w,(mem_iInter.mp h (Classical.choice inferInstance)).1,
    fun z hz => (mem_iInter.mp h ⟨z,hz⟩).2⟩

variable [MetricSpace X] {D : Divisor X}

theorem normMem {q : X} (v : ↥(normalized D M q)) :
    tropicalize (UniformFun.toFun v.val) ∈ M := by
  obtain ⟨f,_,m,_,e⟩ := v.property
  rw [← e]
  exact m

theorem normIff (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    {q : X} {v : X →ᵤ ℝ} : v ∈ normalized D M q ↔
      tropicalize (UniformFun.toFun v) ∈ M ∧ UniformFun.toFun v q = 0 := by
  constructor
  · rintro ⟨f,_,m,z,rfl⟩
    exact ⟨m,z⟩
  rintro ⟨m,z⟩
  obtain ⟨f,h,e⟩ := realSection g sub m
  refine ⟨f,h,?_,?_,?_⟩ <;> rw [e]
  · exact m
  · exact z
  rfl

theorem normLevel (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (hl : l ≠ 0) (q : X) :
    ∃ r : ↥(normalized D M q) → ℝ, Continuous r ∧
      ∀ v, l ⟨_,normMem v⟩ = scalar (r v) := by
  obtain ⟨fin,lip⟩ := formLipschitz g D M sub l hl
  choose r e using (fun v : ↥(normalized D M q) =>
    fin ⟨_,normMem v⟩ (fun h => tropNe g _ (congrArg Subtype.val h)))
  refine ⟨r,?_,e⟩
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have conv : Tendsto (fun z : ↥(normalized D M q) => z.val) (𝓝 v) (𝓝 v.val) :=
    continuous_subtype_val.tendsto v
  have near := Metric.tendstoUniformly_iff.mp
    (UniformFun.tendsto_iff_tendstoUniformly.mp conv) (ε/2) (half_pos hε)
  refine near.mono (fun w h => ?_)
  rw [dist_comm,Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine lip _ _ (UniformFun.toFun v.val) (UniformFun.toFun w.val) _ _ _ rfl rfl (e v) (e w) ?_
  intro x
  exact (Real.dist_eq _ _).ge.trans (h x).le

end TropicalRR.After026
