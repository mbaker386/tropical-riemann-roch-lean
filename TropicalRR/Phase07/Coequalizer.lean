module
public import TropicalRR.Phase07.Boundary

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open After026

theorem coequalizers :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    let g := projection (starCon D)
    let h := (projection (separation (Q D))).comp g
    equalizesAll D g ∧ equalizesAll D h ∧ IsSeparated (H1 D) ∧
    ∀ (N : Type v) [AddCommMonoid N] [Module T N] (a : Free X →ₗ[T] N),
      equalizesAll D a →
        (∃! f : Q D →ₗ[T] N, f.comp g = a) ∧
        (IsSeparated N → ∃! f : H1 D →ₗ[T] N, f.comp h = a) := by
  intro Y _ _ E g h
  have raw : ∀ x y, starPair E x y → g x = g y := by
    intro x y k
    exact Quotient.sound (s := (starCon E).toSetoid) (fun _ q => q _ _ k)
  let p := projection (separation (Q E))
  refine ⟨(rawCriterion _ _ _).mpr raw,(rawCriterion _ _ _).mpr (fun x y k => congrArg p (raw x y k)),
    (separationUniversal.{u,0} (Q E)).1,?_⟩
  intro N _ _ a e
  have desc : ∃! f : Q E →ₗ[T] N, f.comp g = a :=
    (presentationUniversal _ _ N a).mp ((rawCriterion _ _ a).mp e)
  refine ⟨desc,fun sep => ?_⟩
  obtain ⟨f,eq,uniq⟩ := desc
  obtain ⟨k,r,w⟩ := (separationUniversal (Q E)).2.2 N sep f
  refine ⟨k,?_,fun j t => w _ (uniq (j.comp p) t)⟩
  change (k.comp p).comp g = a
  rw [r,eq]

end TropicalRR.After044
