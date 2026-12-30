module
public import TropicalRR.Phase06.RiemannRoch
public import TropicalRR.Phase05.Pairing
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {D E : Divisor X}

theorem tauDegree (g : IsMetricGraph X) (h : MinTest D E) :
    degree E = (tau D : ℤ) := by
  obtain ⟨F,p,_,e⟩ := (evaluationDimension_eq_rank_add_one g D).2.1
  exact (le_antisymm (h.2 _ p.1) (p.2 _ h.1)).trans e

theorem emptyRank (g : IsMetricGraph X) (D : Divisor X) :
    rank D = -1 ↔ EmptySystem D := (testAndRank g D).2.2.1

theorem partnerDegrees :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D E F : Divisor X),
    MinTest D E → MinTest (canonical g - D + E) F →
      (∃ i j : ℕ, h0 D = ↑i ∧ degree E = (i : ℤ) ∧
        h0 (canonical g - D + E) = ↑j ∧ h1 D = ↑j ∧ degree F = (j : ℤ)) ∧
      degree F = genus g - 1 - degree D + degree E ∧ MinTest (canonical g - D) F ∧
      degree (D - E + F) = genus g - 1 ∧
      EmptySystem (canonical g - (D - E + F)) ∧ EmptySystem (D - E + F) := by
  intro X _ g D E F h k
  have de := tauDegree g h
  have df := tauDegree g k
  have z := (emptyRank g (D-E)).mpr h.1.2
  have q := riemannRoch g (D-E)
  rw [z,show canonical g - (D-E) = canonical g - D + E by abel,degreeSub] at q
  have w := riemannRoch g D
  unfold rank at q w
  have e : degree F = genus g - 1 - degree D + degree E := by omega
  have a : tau (canonical g - D + E) = tau (canonical g - D) := by omega
  have eff : 0 ≤ E := h.1.1
  have m : MinTest (canonical g - D) F := by
    obtain ⟨B,p,t⟩ := testAttained g (canonical g-D)
    refine ⟨⟨k.1.1,emptyMono (sub_le_sub (le_add_of_nonneg_right eff) le_rfl) k.1.2⟩,?_⟩
    intro G v
    exact (df.trans ((congrArg (fun n : ℕ => (n : ℤ)) a).trans t.symm)).trans_le (p.2 _ v)
  have b : degree (D-E+F) = genus g - 1 := by rw [degreeAdd,degreeSub]; omega
  have c : EmptySystem (canonical g - (D-E+F)) := by
    rw [show canonical g - (D-E+F) = canonical g - D + E - F by abel]
    exact k.1.2
  have l := riemannRoch g (D-E+F)
  rw [(emptyRank g _).mpr c,b] at l
  have j : h1 D = (tau (canonical g-D+E) : ℕ∞) := by
    rw [(serreDuality g D).1,(evaluationDimension_eq_rank_add_one g _).1,a]
  exact ⟨⟨_,_,(evaluationDimension_eq_rank_add_one g D).1,de,
    (evaluationDimension_eq_rank_add_one g _).1,j,df⟩,e,m,b,c,
    (emptyRank g _).mp (by omega)⟩

omit [MetricSpace X] in
theorem posOnSupp (d : Effective D) {x : X} (p : x ∈ supp D) : 0 < D x :=
  lt_of_le_of_ne (d x) (Finsupp.mem_support_iff.mp p).symm

theorem partnerDisjoint :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D E F : Divisor X,
    MinTest D E → Effective F → EmptySystem (D - E + F) → Disjoint (supp E) (supp F) := by
  intro X _ _ D E F h a u
  apply Set.disjoint_left.mpr
  intro x i j
  have k := removePoint h.1.1 (posOnSupp h.1.1 i)
  have le := sub_nonneg.mp (removePoint a (posOnSupp a j))
  have p : D - (E - point x) ≤ D - E + F := by
    rw [show D - (E - point x) = D - E + point x by abel]
    exact add_le_add le_rfl le
  have c := h.2 _ ⟨k,emptyMono p u⟩
  rw [degreeSub,pointDegree] at c
  omega

theorem choosePartner :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X)
    (D E : Divisor X) (A : Set X), MinTest D E → RankDetermining A →
    ∃ F, supp F ⊆ A ∧ MinTest (canonical g - D + E) F ∧
      MinTest (canonical g - D) F ∧ degree F = rank (canonical g - D) + 1 ∧
      degree (D - E + F) = genus g - 1 ∧ EmptySystem (D - E + F) ∧
      Disjoint (supp E) (supp F) := by
  intro X _ g D E A h r
  obtain ⟨F,k,s⟩ := r (canonical g-D+E)
  obtain ⟨_,_,m,e,_,z⟩ := partnerDegrees g D E F h k
  exact ⟨F,s,k,m,by rw [tauDegree g m,rank,sub_add_cancel],e,z,
    partnerDisjoint g D E F h k.1.1 z⟩

end TropicalRR.After036
