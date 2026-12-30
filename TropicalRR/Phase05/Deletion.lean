module
public import TropicalRR.Phase05.SeriesUpper

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable {k : ℕ}

theorem strictSum {I : Type v} (s : Finset I) (u : I → ℝ) (a : ℝ) :
    scalar a < ∑ j ∈ s, scalar (u j) ↔ ∀ j ∈ s, a < u j := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact iff_of_true (lt_of_le_of_ne (MinTropical.le_zero (scalar a)) (scalarNe a)) (by simp)
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.forall_mem_insert]
    change scalar a < min (scalar (u i)) (∑ j ∈ s, scalar (u j)) ↔ _
    rw [lt_min_iff,ih,← not_le,scalarLe,not_le]

theorem deleteAt (f : Fin k → X → ℝ) (a : Fin k → ℝ) (i : Fin k) :
    (∑ j, scalar (a j) • tropicalize (f j)) =
      ∑ j ∈ Finset.univ.erase i, scalar (a j) • tropicalize (f j) ↔
      ∀ x, ¬ ∀ j, i ≠ j → f i x + a i < f j x + a j := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),addsIff]
  apply forall_congr'
  intro x
  simp only [plusReal,Finset.sum_apply,tropicalize]
  rw [← not_lt,strictSum]
  simp only [Finset.mem_erase,Finset.mem_univ,and_true,ne_comm]

theorem dependenceByDeletion :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
    ∀ (k : ℕ) (f : Fin k → X → ℝ),
    ¬ independent f ↔ ∃ a : Fin k → ℝ, ∀ i,
      (∑ j : Fin k, scalar (a j) • tropicalize (f j)) =
        ∑ j ∈ Finset.univ.erase i, scalar (a j) • tropicalize (f j) := by
  intro X _ _ k f
  cases k with
  | zero =>
    exact iff_of_true (fun h => by obtain ⟨_,i,_⟩ := h 0; exact Fin.elim0 i)
      ⟨0,fun i => Fin.elim0 i⟩
  | succ k =>
    simp only [independent,not_forall,not_exists,deleteAt]
    exact exists_congr (fun _ => forall_comm)

theorem deletionIn {M : Submodule T (X → T)} (p : Fin k → M) (f : Fin k → X → ℝ)
    (h : ∀ i, (p i).val = tropicalize (f i)) (a : Fin k → ℝ) (i : Fin k) :
    (∑ j, scalar (a j) • p j) = ∑ j ∈ Finset.univ.erase i, scalar (a j) • p j ↔
      (∑ j, scalar (a j) • tropicalize (f j)) =
        ∑ j ∈ Finset.univ.erase i, scalar (a j) • tropicalize (f j) := by
  have inj : Function.Injective M.subtype := Subtype.val_injective
  rw [← inj.eq_iff]
  simp only [map_sum,map_smul,Submodule.subtype_apply,h]

theorem transportFamily {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (g : IsMetricGraph X) (l : IsMetricGraph Y) {E : Divisor Y}
    {M : Submodule T (X → T)} {N : Submodule T (Y → T)}
    (sub : (N : Set (Y → T)) ⊆ H0 E) (e : M ≃ₗ[T] N)
    {f : Fin k → X → ℝ} (m : ∀ i, tropicalize (f i) ∈ M) (w : independent f) :
    (k : ℕ∞) ≤ independenceRank N := by
  let p : Fin k → M := fun i => ⟨_,m i⟩
  have n (i) : e (p i) ≠ 0 := by
    rw [← map_zero e,e.injective.ne_iff]
    exact fun z => tropNe g (f i) (congrArg Subtype.val z)
  choose u _ h using fun i => sectionRep sub (e (p i)) (n i)
  have a (i) : tropicalize (u i).val ∈ N := by rw [← h]; exact (e (p i)).property
  apply rankBound a
  by_contra r
  obtain ⟨b,d⟩ := (dependenceByDeletion l _ _).mp r
  apply (dependenceByDeletion g _ _).mpr _ w
  refine ⟨b,fun i => (deletionIn p f (fun _ => rfl) b i).mp (e.injective ?_)⟩
  simp only [map_sum,map_smul]
  exact (deletionIn (fun i => e (p i)) (fun i => (u i).val) h b i).mpr (d i)

theorem independenceInvariant :
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y],
    IsMetricGraph X → IsMetricGraph Y →
    ∀ (D : Divisor X) (E : Divisor Y) (M : Submodule T (X → T)) (N : Submodule T (Y → T)),
      (↑M : Set (X → T)) ⊆ H0 D → (↑N : Set (Y → T)) ⊆ H0 E →
      Nonempty (M ≃ₗ[T] N) → independenceRank M = independenceRank N := by
  rintro X Y _ _ g l D E M N sub t ⟨e⟩
  apply le_antisymm <;> apply sSup_le
  · rintro _ ⟨k,f,m,w,rfl⟩
    exact transportFamily g l t e m w
  rintro _ ⟨k,f,m,w,rfl⟩
  exact transportFamily l g sub e.symm m w

end TropicalRR.After026
