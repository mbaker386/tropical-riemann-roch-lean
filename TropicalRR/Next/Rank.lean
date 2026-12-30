module
public import TropicalRR.Next.Principal

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable {D E : Divisor X}

theorem degreeAdd (D E : Divisor X) : degree (D + E) = degree D + degree E :=
  map_add Finsupp.degree D E

theorem degreeSub (D E : Divisor X) : degree (D - E) = degree D - degree E :=
  map_sub Finsupp.degree D E

theorem degreeNonneg (h : Effective D) : 0 ≤ degree D :=
  Finset.sum_nonneg fun x _ => h x

theorem degreeMono (h : D ≤ E) : degree D ≤ degree E := by
  have k := degreeNonneg (D := E-D) (sub_nonneg.mpr h)
  rwa [degreeSub,sub_nonneg] at k

theorem zeroDegree (h : Effective D) (z : degree D = 0) : D = 0 := by
  ext x
  have a : 0 ≤ D x := h x
  have b : D x ≤ degree D := by
    by_cases u : D x = 0
    · exact u.trans_le (degreeNonneg h)
    exact Finset.single_le_sum (f := fun y => D y) (fun y _ => h y)
      (Finsupp.mem_support_iff.mpr u)
  exact le_antisymm (b.trans_eq z) a

variable [MetricSpace X]

theorem sectionMono (h : D ≤ E) (f : RationalFunction X) (w : FiniteSection D f) :
    FiniteSection E f := le_trans w (add_le_add_left h _)

theorem emptyMono (h : D ≤ E) (a : EmptySystem E) : EmptySystem D :=
  fun ⟨f,w⟩ => a ⟨f,sectionMono h f w⟩

theorem largeTest (a : Effective E) (h : degree D < degree E) : Test D E := by
  refine ⟨a,?_⟩
  rintro ⟨f,u⟩
  have w := degreeNonneg u
  rw [degreeAdd,principalDegree,degreeSub] at w
  omega

theorem testAttained (g : IsMetricGraph X) (D : Divisor X) :
    ∃ E, MinTest D E ∧ degree E = (tau D : ℤ) := by
  obtain ⟨M⟩ := g
  let x := (M.edge ⟨0,M.nonempty⟩).src
  let n := (degree D).toNat + 1
  let E : Divisor X := Finsupp.single x (n:ℤ)
  have a : Effective E := by
    intro y
    change 0 ≤ Finsupp.single x (n:ℤ) y
    rw [Finsupp.single_apply]
    split <;> omega
  have b : degree E = n := Finsupp.degree_single _ _
  let S := {j : ℕ | ∃ F, Test D F ∧ degree F = (j:ℤ)}
  have u : S.Nonempty := ⟨n,E,largeTest a (by rw [b]; unfold n; omega),b⟩
  obtain ⟨F,h,t⟩ := show tau D ∈ S from Nat.sInf_mem u
  refine ⟨F,⟨h,?_⟩,t⟩
  intro B w
  have i := degreeNonneg w.1
  have r : tau D ≤ (degree B).toNat :=
    Nat.sInf_le (s := S) (show _ ∈ S from ⟨B,w,by omega⟩)
  omega

theorem containsIff (D E : Divisor X) (h : Effective E) :
    (∃ F ∈ completeSystem D, E ≤ F) ↔ ¬ EmptySystem (D-E) := by
  rw [EmptySystem,not_not]
  constructor
  · rintro ⟨_,⟨_,f,rfl⟩,w⟩
    refine ⟨f,?_⟩
    rwa [FiniteSection,Effective,sub_add_eq_add_sub,sub_nonneg]
  rintro ⟨f,w⟩
  rw [FiniteSection,Effective,sub_add_eq_add_sub,sub_nonneg] at w
  exact ⟨_,⟨le_trans h w,f,rfl⟩,w⟩

theorem testAndRank :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    (∀ E, Effective E → degree D < degree E → Test D E) ∧
    (∃ E, MinTest D E ∧ degree E = (tau D : ℤ)) ∧
    (rank D = -1 ↔ EmptySystem D) ∧ (∀ D', D ≤ D' → rank D ≤ rank D') ∧
    (∀ k : ℕ, (k : ℤ) ≤ rank D ↔
      ∀ E, Effective E → degree E ≤ (k : ℤ) → ∃ F ∈ completeSystem D, E ≤ F) := by
  intro X _ g D
  obtain ⟨E,e,t⟩ := testAttained g D
  refine ⟨fun _ => largeTest,⟨E,e,t⟩,?_,?_,?_⟩
  · unfold rank
    constructor
    · intro h
      have w := e.1.2
      rwa [zeroDegree e.1.1 (by omega),sub_zero] at w
    intro h
    have w := e.2 0 ⟨le_rfl,by rwa [sub_zero]⟩
    have z : degree (0 : Divisor X) = 0 := map_zero Finsupp.degree
    omega
  · intro D' h
    obtain ⟨F,f,s⟩ := testAttained g D'
    have w := e.2 F ⟨f.1.1,emptyMono (sub_le_sub_right h F) f.1.2⟩
    unfold rank
    omega
  intro k
  unfold rank
  constructor
  · intro h F a b
    apply (containsIff D F a).mpr
    intro w
    have p := e.2 F ⟨a,w⟩
    omega
  intro h
  by_contra n
  exact (containsIff D E e.1.1).mp (h E e.1.1 (by omega)) e.1.2

end TropicalRR.Next
