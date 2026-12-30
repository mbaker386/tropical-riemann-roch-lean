module
public import TropicalRR.Phase07.LowerKernel
public import TropicalRR.Phase07.ExampleDimensions

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo After026 After036
variable [MetricSpace X] {p : X}

theorem constantMembership (g : IsMetricGraph X) (s : X → T) :
    s ∈ H0 0 ↔ ∃ t : T, ∀ x, s x = t := by
  constructor
  · rintro (rfl|⟨f,u,rfl⟩)
    · exact ⟨0,fun _ => rfl⟩
    obtain ⟨a,w⟩ := (zeroFinite f).mp u
    exact ⟨scalar a,fun x => congrArg scalar (w x)⟩
  rintro ⟨t,e⟩
  rcases scalarCases t with rfl|⟨a,rfl⟩
  · exact .inl (funext e)
  obtain ⟨f,v,_⟩ := rationalConst g a
  exact .inr ⟨f,(zeroFinite f).mpr ⟨a,v⟩,funext fun x =>
    (congrArg scalar (v x)).trans (e x).symm⟩

theorem properConstants (g : IsMetricGraph X) {c : Chart X} {f : RationalFunction X}
    (z : ∀ t ∈ c.dom, f.val (c.run t) = t) (d : principal f = point c.dst - point c.src)
    {A R : Submodule T (X → T)} (u : (A : Set _) = H0 (0 : Divisor X))
    (r : (R : Set _) = H0 (point c.src)) : A < R := by
  constructor
  · intro x hx
    apply r.symm.subset
    rcases u.subset hx with h|⟨k,a,b⟩
    · exact .inl h
    exact .inr ⟨k,sectionMono (pointNonneg _) k a,b⟩
  intro le
  have h : tropicalize f.val ∈ R := r.symm.subset (.inr ⟨f,by
    rw [FiniteSection,d,add_comm,sub_add_cancel]; exact pointNonneg _,rfl⟩)
  obtain ⟨t,k⟩ := (constantMembership g _).mp (u.subset (le h))
  have e := scalarInj ((k c.src).trans (k c.dst).symm)
  exact c.pos.ne ((z _ (zeroDom _)).symm.trans (e.trans (z _ (lenDom _))))

theorem notKernel (g : IsMetricGraph X) {A R : Submodule T (X → T)} {D : Divisor X}
    (u : (A : Set _) = H0 (0 : Divisor X)) (r : (R : Set _) = H0 D) (i : A < R)
    (N : Type v) [AddCommMonoid N] [Module T N] (f : R →ₗ[T] N) :
    LinearMap.ker f ≠ LinearMap.range (Submodule.inclusion i.le) := by
  intro eq
  have vanish (c : R) (t : ∃ a : T, ∀ x, c.val x = a) : f c = 0 := by
    apply LinearMap.mem_ker.mp
    rw [eq]
    exact ⟨⟨c.val,u.symm.subset ((constantMembership g _).mpr t)⟩,rfl⟩
  have all (s : R) : f s = 0 := by
    apply lowerKernel R N f vanish s
    obtain z|⟨k,_,e⟩ := r.subset s.property
    · exact ⟨0,0,fun _ => rfl,fun x => le_of_eq (congrFun z.symm x)⟩
    have cp := compactModel g.some
    obtain ⟨b,l⟩ := (isCompact_univ.bddBelow_image (ratContinuous k).continuousOn)
    let c := fun _ : X => scalar b
    have hc : c ∈ A := u.symm.subset ((constantMembership g c).mpr ⟨scalar b,fun _ => rfl⟩)
    refine ⟨⟨c,i.le hc⟩,scalar b,fun _ => rfl,fun x => ?_⟩
    rw [← e]
    exact scalarLe.mpr (l ⟨x,mem_univ _,rfl⟩)
  apply i.not_ge
  intro x hx
  have t := LinearMap.mem_ker.mpr (all ⟨x,hx⟩)
  rw [eq] at t
  obtain ⟨c,a⟩ := t
  exact (show c.val = x from congrArg Subtype.val a) ▸ c.property

end TropicalRR.After044
