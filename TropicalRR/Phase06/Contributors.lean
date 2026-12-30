module
public import TropicalRR.Phase06.IntervalExample
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X]

theorem sectionFunctional (g : IsMetricGraph X) {E : Divisor X} {f : X → ℝ}
    (m : tropicalize f ∈ H0 E) :
    ∃ L : Dual (H1 (canonical g - E)), ∀ x, L (pointClass (canonical g - E) x) = scalar (f x) := by
  have h : tropicalize f ∈ range (pointEvaluation (canonical g - E)) := by
    rw [dualImage g,sub_sub_cancel]
    exact m
  obtain ⟨L,w⟩ := h
  exact ⟨L,congrFun w⟩

theorem coordSection (g : IsMetricGraph X) {c : Chart X} (h : UnitInterval c) :
    ∃ z : X → ℝ, (∀ t ∈ c.dom, z (c.run t) = t) ∧ tropicalize z ∈ H0 (point c.src) := by
  obtain ⟨k,v,q⟩ := coordinateExists g c h
  exact ⟨k.val,v,.inr ⟨k,by rw [FiniteSection,q,add_comm,sub_add_cancel]; exact pointNonneg _,rfl⟩⟩

theorem zeroMember (g : IsMetricGraph X) {D : Divisor X} (h : Effective D) :
    tropicalize (fun _ => 0) ∈ H0 D := by
  obtain ⟨k,p,e⟩ := zeroSection g h
  exact .inr ⟨k,p,congrArg tropicalize (funext e)⟩

theorem intervalContributors :
  ∀ {Z : Type u} [MetricSpace Z] (g : IsMetricGraph Z) (c : Chart Z), UnitInterval c →
    let D := canonical g - point c.src
    ∃ U V : Dual (H1 D),
      (∀ t ∈ c.dom, U (pointClass D (c.run t)) = 1 ∧ V (pointClass D (c.run t)) = scalar t) ∧
      ∀ a ∈ c.dom, ∀ s ∈ c.dom, ∀ b ∈ c.dom, a < s → s < b →
        pointClass D (c.run s) = scalar (s-a) • pointClass D (c.run a) + pointClass D (c.run b) ∧
        U (pointClass D (c.run s)) = U (pointClass D (c.run b)) ∧
        U (pointClass D (c.run b)) < U (scalar (s-a) • pointClass D (c.run a)) ∧
        V (pointClass D (c.run s)) = V (scalar (s-a) • pointClass D (c.run a)) ∧
        V (scalar (s-a) • pointClass D (c.run a)) < V (pointClass D (c.run b)) := by
  intro Z _ g c h D
  obtain ⟨U,u⟩ := sectionFunctional g (zeroMember g (pointNonneg c.src))
  obtain ⟨z,v,m⟩ := coordSection g h
  obtain ⟨V,w⟩ := sectionFunctional g m
  have r (t) (a : t ∈ c.dom) : V (pointClass D (c.run t)) = scalar t :=
    (w _).trans (congrArg scalar (v t a))
  refine ⟨U,V,fun t ht => ⟨(u _).trans scalarZero,r _ ht⟩,?_⟩
  intro a ha s hs b hb l k
  refine ⟨classInterpolation g h ha hs hb l k,(u _).trans (u _).symm,?_,?_,?_⟩
  · rw [map_smul,smul_eq_mul,u,u,scalarProd,scalarStrict]
    linarith
  · rw [map_smul,smul_eq_mul,r _ hs,r _ ha,scalarProd,sub_add_cancel]
  rw [map_smul,smul_eq_mul,r _ hb,r _ ha,scalarProd,sub_add_cancel,scalarStrict]
  exact k

end TropicalRR.After036
