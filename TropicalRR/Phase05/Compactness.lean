module
public import TropicalRR.Phase05.CompactImage
public import TropicalRR.Phase05.Order
public import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Filter
open scoped Topology UniformConvergence

def constU (X : Type u) (a : ℝ) : X →ᵤ ℝ := UniformFun.ofFun (fun _ => a)

theorem constCont : Continuous (constU X) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply UniformFun.tendsto_iff_tendstoUniformly.mpr
  rw [Metric.tendstoUniformly_iff]
  intro ε e
  exact mem_of_superset (Metric.ball_mem_nhds a e) fun b hb _ =>
    (dist_comm _ _).trans_lt (Metric.mem_ball.mp hb)

def center (q : X) (u : X →ᵤ ℝ) : X →ᵤ ℝ := u - constU X (UniformFun.toFun u q)

theorem centerCont (q : X) : Continuous (center q) :=
  continuous_id.sub (constCont.comp (valueContinuous q))

variable [MetricSpace X] {D : Divisor X}

theorem shiftRat (g : IsMetricGraph X) (f : RationalFunction X) (a : ℝ) :
    ∃ k : RationalFunction X, (∀ x, k.val x = f.val x + a) ∧ principal k = principal f := by
  obtain ⟨l,h,z⟩ := rationalConst g a
  obtain ⟨k,e,u⟩ := rationalAdd f l
  exact ⟨k,fun x => by rw [e,Pi.add_apply,h],by rw [u,z,add_zero]⟩

theorem shiftFinite (g : IsMetricGraph X) (f : RationalFunction X) (hf : FiniteSection D f)
    (a : ℝ) :
    ∃ k : RationalFunction X, (∀ x, k.val x = f.val x + a) ∧ principal k = principal f ∧
      FiniteSection D k := by
  obtain ⟨k,e,h⟩ := shiftRat g f a
  exact ⟨k,e,h,by rw [FiniteSection,h]; exact hf⟩

theorem centerMem (g : IsMetricGraph X) (q : X) (f : RationalFunction X)
    (hf : FiniteSection D f) :
    center q (UniformFun.ofFun f.val) ∈ normalized D (H0 D) q ∧
    chips D (center q (UniformFun.ofFun f.val)) = D + principal f := by
  obtain ⟨k,v,p,h⟩ := shiftFinite g f hf (-f.val q)
  have eq : UniformFun.ofFun k.val = center q (UniformFun.ofFun f.val) := by
    apply UniformFun.toFun.injective
    funext x
    change k.val x = f.val x - f.val q
    rw [v,sub_eq_add_neg]
  exact ⟨⟨k,h,.inr ⟨k,h,rfl⟩,by rw [v,add_neg_cancel],eq⟩,by rw [← eq,chipsEq,p]⟩

theorem graphPoint (g : IsMetricGraph X) : Nonempty X := by
  obtain ⟨M⟩ := g
  exact ⟨(M.edge ⟨0,M.nonempty⟩).src⟩

theorem compactness :
  ∀ {Y : Type u} [MetricSpace Y], IsMetricGraph Y → ∀ D : Divisor Y,
    (∀ (f : RationalFunction Y), FiniteSection D f → ∀ c, Segment c →
      ∀ m, HasOutgoing f.val c m → |m| ≤ degree (positivePart D)) ∧
    (∀ q, IsCompact (normalized D (H0 D) q)) ∧
    (∀ (f : ℕ → RationalFunction Y) (h : Y → ℝ), (∀ j, FiniteSection D (f j)) →
      TendstoUniformly (fun j => (f j).val) h atTop →
      ∃ k : RationalFunction Y, k.val = h ∧ FiniteSection D k ∧
        ∀ g : Y → ℝ, Continuous g →
          Tendsto (fun j => integrate (D + principal (f j)) g) atTop
            (𝓝 (integrate (D + principal k) g))) := by
  intro Y _ g D
  refine ⟨fun _ hf => everySlope hf,fun q => normCompact D q g,?_⟩
  intro f h hf un
  obtain ⟨q⟩ := graphPoint g
  let v (j : ℕ) := center q (UniformFun.ofFun (f j).val)
  let w := center q (UniformFun.ofFun h)
  have conv : Tendsto v atTop (𝓝 w) :=
    ((centerCont q).tendsto _).comp (UniformFun.tendsto_iff_tendstoUniformly.mpr un)
  have ok (j : ℕ) : v j ∈ normalized D (H0 D) q := (centerMem g q _ (hf j)).1
  have mem : w ∈ normalized D (H0 D) q :=
    (normCompact D q g).isClosed.mem_of_tendsto conv (Eventually.of_forall ok)
  have rat : ∃ k : RationalFunction Y, k.val = h ∧ FiniteSection D k ∧
      chips D w = D + principal k := by
    obtain ⟨u,a,_,_,eq⟩ := mem
    obtain ⟨k,y,z,b⟩ := shiftFinite g u a (h q)
    refine ⟨k,?_,b,by rw [← eq,chipsEq,z]⟩
    funext x
    have e : u.val x = h x - h q := congrArg (fun b => UniformFun.toFun b x) eq
    rw [y,e,sub_add_cancel]
  obtain ⟨k,kh,kf,ke⟩ := rat
  refine ⟨k,kh,kf,fun r c => ?_⟩
  have C : Tendsto (fun j => (⟨v j,ok j⟩ : ↥(normalized D (H0 D) q))) atTop (𝓝 ⟨w,mem⟩) :=
    tendsto_subtype_rng.mpr conv
  have t := ((weakContinuous D q g r c).tendsto _).comp C
  change Tendsto (fun j => pair r (chips D (v j))) atTop (𝓝 (pair r (chips D w))) at t
  have E (j) : chips D (v j) = D + principal (f j) := (centerMem g q _ (hf j)).2
  simpa only [E,ke,pairEq] using t

end TropicalRR.After026
