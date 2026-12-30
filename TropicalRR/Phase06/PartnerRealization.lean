module
public import TropicalRR.Phase06.Vanishing
public import TropicalRR.Phase06.PartnerChoice

import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

theorem disjointParts {E F : Divisor X} (a : Effective E) (b : Effective F)
    (n : Disjoint (supp E) (supp F)) :
    positivePart (E-F) = E ∧ negativePart (E-F) = F := by
  have atX (x : X) : positivePart (E-F) x = E x ∧ negativePart (E-F) x = F x := by
    have l : 0 ≤ E x := a x
    have r : 0 ≤ F x := b x
    rw [pp,np,Finsupp.sub_apply]
    by_cases p : E x = 0
    · omega
    have z : F x = 0 := by_contra fun q =>
      disjoint_left.mp n (Finsupp.mem_support_iff.mpr p) (Finsupp.mem_support_iff.mpr q)
    omega
  exact ⟨Finsupp.ext fun x => (atX x).1,Finsupp.ext fun x => (atX x).2⟩

theorem realizePartner :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D E F : Divisor X),
    Effective E → Effective F → Disjoint (supp E) (supp F) →
    degree (D - E + F) = genus g - 1 → EmptySystem (D - E + F) →
    ∀ M : Model X, Supports M D → Supports M E → Supports M F →
      ∃ t, Generic M t ∧ b M (D - E + F) t = 0 ∧
        positivePart (b M D t) = E ∧ negativePart (b M D t) = F := by
  intro X _ g D E F e f n v h M d u w
  obtain ⟨t,k,z⟩ := zeroDefect g (supportSum (supportSub d u) w) h v
  refine ⟨t,k,z,?_⟩
  rw [defectIncrement M _ _ (supportSub d u) w,subtractDefect d u] at z
  have l : b M D t = E-F := by
    rw [eq_sub_iff_add_eq]
    exact sub_eq_zero.mp (by rw [show b M D t + F - E = b M D t - E + F by abel,z])
  rw [l]
  exact disjointParts e f n

theorem complementaryTestDivisors :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D E : Divisor X) (A : Set X),
    MinTest D E → RankDetermining A →
    ∃ F, MinTest (canonical g - D) F ∧ supp F ⊆ A ∧ Disjoint (supp E) (supp F) ∧
      degree (D - E + F) = genus g - 1 ∧ EmptySystem (D - E + F) ∧
      (∀ M : Model X, Supports M D → Supports M E → Supports M F →
        ∃ t : M.Height, Generic M t ∧ positivePart (b M D t) = E ∧ negativePart (b M D t) = F) := by
  intro X _ g D E A e a
  obtain ⟨F,s,k,m,_,d,h,n⟩ := choosePartner g D E A e a
  refine ⟨F,m,s,n,d,h,?_⟩
  intro M u v w
  obtain ⟨t,p,_,b⟩ := realizePartner g D E F e.1.1 k.1.1 n d h M u v w
  exact ⟨t,p,b⟩

end TropicalRR.After036
