module
public import TropicalRR.Phase05.Distinct
public import TropicalRR.Phase05.Incidence

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable {I : Type v} [Fintype I]

def tupleDiv (p : I → X) : Divisor X := ∑ i, point (p i)

theorem tupleDegree (p : I → X) : degree (tupleDiv p) = (Fintype.card I : ℤ) := by
  simp [degree,tupleDiv,point]

theorem tupleEffective (p : I → X) : Effective (tupleDiv p) :=
  Finset.sum_nonneg (fun i _ => pointNonneg (p i))

theorem tupleAt (p : I ↪ X) (i : I) : tupleDiv p (p i) = 1 := by
  rw [tupleDiv,Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [point]
  intro j _ n
  exact Finsupp.single_eq_of_ne (fun e => n (p.injective e.symm))

theorem tupleOutside (p : I → X) {x : X} (h : x ∉ range p) : tupleDiv p x = 0 := by
  rw [tupleDiv,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun i _ => Finsupp.single_eq_of_ne (fun e => h ⟨i,e.symm⟩))

theorem tupleSimple (p : I ↪ X) (x : X) : tupleDiv p x ≤ 1 := by
  by_cases h : x ∈ range p
  · obtain ⟨i,rfl⟩ := h
    rw [tupleAt]
  rw [tupleOutside _ h]
  exact zero_le_one

variable [MetricSpace X] {D E : Divisor X} {M : Submodule T (X → T)}

theorem fullTest (car : (↑M : Set (X → T)) = H0 D) : subTest D E M ↔ Test D E := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,?_⟩⟩
  · rintro ⟨f,v⟩
    rw [FiniteSection,Effective,sub_add_eq_add_sub,sub_nonneg] at v
    have a : FiniteSection D f := le_trans h.1 v
    exact h.2 ⟨f,a,car.symm.subset (.inr ⟨f,a,rfl⟩),v⟩
  rintro ⟨f,_,_,v⟩
  exact h.2 ⟨f,by rwa [FiniteSection,Effective,sub_add_eq_add_sub,sub_nonneg]⟩

theorem simpleSub (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (cp : ∃ q, IsCompact (normalized D M q)) (h : subTest D E M) {k : ℕ} (d : degree E = k) :
    ∃ p : Fin k ↪ X, subTest D (tupleDiv p) M := by
  obtain ⟨p,r⟩ := enumerate h.1 d
  have closed := closedIncidence g D M sub cp (fun _ : Fin k => 1)
  simp only [Nat.cast_one] at closed
  have fail : p ∈ _ := (show p ∈ {w : Fin k → X | ∃ f : RationalFunction X,
      FiniteSection D f ∧ tropicalize f.val ∈ M ∧ tupleDiv w ≤ D + principal f}ᶜ from by
    intro a
    apply h.2
    rw [r]
    exact a)
  obtain ⟨q,u,_⟩ := freshTuple g ∅ closed.isOpen_compl ⟨p,fail⟩
  exact ⟨q,tupleEffective q,u⟩

theorem simpleAtTau (g : IsMetricGraph X) (D : Divisor X) :
    ∃ p : Fin (tau D) ↪ X, MinTest D (tupleDiv p) := by
  obtain ⟨R,car,_⟩ := sectionModule g D
  have cp : ∃ q, IsCompact (normalized D R q) := by rw [car]; exact fullCompact g D
  obtain ⟨E,h,d⟩ := testAttained g D
  obtain ⟨p,w⟩ := simpleSub g car.subset cp ((fullTest car).mpr h.1) d
  refine ⟨p,(fullTest car).mp w,fun F a => ?_⟩
  rw [tupleDegree,Fintype.card_fin,← d]
  exact h.2 F a

theorem simpleTest :
  ∀ {Y : Type u} [MetricSpace Y], IsMetricGraph Y → ∀ D : Divisor Y,
    ∃ E, MinTest D E ∧ ∀ y, E y ≤ 1 := by
  intro Y _ g D
  obtain ⟨p,h⟩ := simpleAtTau g D
  exact ⟨_,h,tupleSimple p⟩

end TropicalRR.After026
