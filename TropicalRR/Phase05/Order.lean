module
public import TropicalRR.Next.Systems

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

theorem orderLaws :
  ∀ {M : Type u} [AddCommMonoid M] [Module T M],
    (∀ m : M, tropLE m m ∧ tropLE m 0) ∧
    (∀ m n : M, tropLE m n → tropLE n m → m = n) ∧
    (∀ m n p : M, tropLE m n → tropLE n p → tropLE m p) ∧
    (∀ {N : Type v} [AddCommMonoid N] [Module T N] (φ : M →ₗ[T] N),
      ∀ m n, tropLE m n → tropLE (φ m) (φ n)) := by
  intro M _ _
  unfold tropLE
  refine ⟨fun m => ⟨?_,add_zero _⟩,?_,?_,?_⟩
  · have h := congrArg (fun a : T => a • m) (MinTropical.add_self (1 : T))
    simpa only [add_smul,one_smul] using h
  · intro m n h k
    exact h.symm.trans ((add_comm m n).trans k)
  · intro m n p h k
    calc
      m + p = m + n + p := by rw [h]
      _ = m := by rw [add_assoc,k,h]
  · intro N _ _ φ m n h
    rw [← map_add,h]

theorem scalarLe {a b : ℝ} : scalar a ≤ scalar b ↔ a ≤ b := by
  exact WithTop.coe_le_coe

theorem scalarInj : Function.Injective scalar :=
  fun _ _ h => le_antisymm (scalarLe.mp h.le) (scalarLe.mp h.ge)

theorem scalarNe (a : ℝ) : scalar a ≠ 0 := MinTropical.trop_coe_ne_zero a

theorem addsIff {f g : X → T} : f + g = f ↔ f ≤ g :=
  ⟨fun h x => MinTropical.add_eq_left_iff.mp (congrFun h x),
   fun h => funext fun x => MinTropical.add_eq_left (h x)⟩

theorem pointOrder :
  (∀ a b : T, tropLE a b ↔ a ≤ b) ∧
  (∀ {X : Type u} (f g : X → T), tropLE f g ↔ f ≤ g) ∧
  (∀ a b : ℝ, scalar a ≤ scalar b ↔ a ≤ b) ∧
  scalar 0 = 1 ∧ (∀ a, scalar a ≠ 0) ∧ (∀ a : T, a ≤ 0) := by
  exact ⟨fun _ _ => MinTropical.add_eq_left_iff,fun _ _ => addsIff,fun _ _ => scalarLe,
    scalarZero,scalarNe,MinTropical.le_zero⟩

theorem leastAtSample :
  ∀ {X : Type u} {I : Type v} (S : Set (X → T)) (u : X → T) (_ : u ∈ S)
    (_ : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S) (p : I → X),
    (∀ f ∈ S, (∀ i, u (p i) ≤ f (p i)) → u ≤ f) ↔
      IsLeast {f ∈ S | ∀ i, f (p i) = u (p i)} u := by
  intro X I S u hu add p
  constructor
  · intro H
    exact ⟨⟨hu,fun _ => rfl⟩,fun f hf => H f hf.1 (fun i => (hf.2 i).ge)⟩
  intro H f hf le
  have h : u ≤ u + f := H.2 ⟨add u hu f hf,fun i => MinTropical.add_eq_left (le i)⟩
  intro x
  exact (h x).trans (show u x + f x ≤ f x from min_le_right (u x) (f x))

theorem cancelScalar (a : ℝ) (s : T) : scalar (-a) * (scalar a * s) = s := by
  rw [← mul_assoc,scalarProd,neg_add_cancel,scalarZero,one_mul]

theorem multOrder (a : ℝ) {s t : T} : scalar a * s ≤ scalar a * t ↔ s ≤ t := by
  have mono (b : ℝ) {x y : T} (h : x ≤ y) : scalar b * x ≤ scalar b * y := by
    rw [← MinTropical.add_eq_left_iff,← mul_add,MinTropical.add_eq_left h]
  exact ⟨fun h => by simpa only [cancelScalar] using mono (-a) h,mono a⟩

theorem multNonzero (a : ℝ) {s : T} : scalar a * s ≠ 0 ↔ s ≠ 0 := by
  constructor
  · rintro h rfl
    exact h (mul_zero _)
  intro h e
  apply h
  calc
    s = _ := (cancelScalar a s).symm
    _ = 0 := by rw [e,mul_zero]

end TropicalRR.After026
