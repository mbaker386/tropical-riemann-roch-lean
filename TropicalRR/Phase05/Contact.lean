module
public import TropicalRR.Phase05.Direct
public import TropicalRR.Phase05.Lower
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable {k : ℕ} {M : Submodule T (X → T)}

theorem noContactMin [Nonempty (Fin k)] (p : Fin k ↪ X) (a : Fin k → ℝ)
    {u : X → ℝ} (h : normal M (sampleForm M p a) u) (i : Fin k)
    (gap : a i < u (p i)) (v : X → ℝ) (m : tropicalize v ∈ M)
    (w : ∀ j, v (p i) - a i ≤ v (p j) - a j) : False := by
  let s : M := ⟨_,m⟩
  have e := sampleAt M p a s v rfl i w
  have b := (h.2.1 s _).mp e.ge (p i)
  have r : v (p i) - a i ≤ v (p i) - u (p i) := by
    have t : u (p i) + (v (p i) - a i) ≤ v (p i) := scalarLe.mp b
    linarith
  exact (sub_lt_sub_left gap (v (p i))).not_ge r

variable [MetricSpace X] {D : Divisor X}

theorem deletedTest [Nonempty (Fin k)] (p : Fin k ↪ X) (a : Fin k → ℝ)
    {u : X → ℝ} (h : normal M (sampleForm M p a) u)
    (sel : ∀ f : RationalFunction X, FiniteSection D f → tropicalize f.val ∈ M →
      ∀ i, (∀ j, f.val (p i) - a i ≤ f.val (p j) - a j) → (D+principal f) (p i) < 1)
    (i : Fin k) (gap : a i < u (p i)) :
    subTest D (tupleDiv p - point (p i)) M := by
  have pos : 0 < tupleDiv p (p i) := by rw [tupleAt]; exact zero_lt_one
  refine ⟨removePoint (tupleEffective _) pos,?_⟩
  rintro ⟨f,v,m,r⟩
  obtain ⟨j,w⟩ := finiteMinimum (fun j => f.val (p j) - a j)
  have n : j ≠ i := by
    rintro rfl
    exact noContactMin p a h j gap f.val m w
  have t := r (p j)
  rw [Finsupp.sub_apply,tupleAt,point,Finsupp.single_eq_of_ne (p.injective.ne n),sub_zero] at t
  exact (sel f v m j w).not_ge t

theorem selectedSample (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (hk : 0 < k) (p : Fin k ↪ X) (a : Fin k → ℝ)
    (low : ∀ E, subTest D E M → (k : ℤ) ≤ degree E)
    (sel : ∀ f : RationalFunction X, FiniteSection D f → tropicalize f.val ∈ M →
      ∀ i, (∀ j, f.val (p i) - a i ≤ f.val (p j) - a j) → (D+principal f) (p i) < 1)
    {u : X → ℝ} (h : normal M (sampleForm M p a) u) :
    SampleSize (M : Set (X → T)) k := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨f,v,rfl⟩ := realSection g sub h.1
  obtain ⟨b,_,least⟩ := normalBounds p a h
  have eq (i) : a i = f.val (p i) := by
    by_contra n
    have w := low _ (deletedTest p a h sel i ((b i).lt_of_ne n))
    rw [degreeSub,pointDegree,tupleDegree,Fintype.card_fin] at w
    omega
  refine ⟨hk,_,h.1,tropNe g _,fun x => scalarNe _,(singleException g D M sub f v h.1 k).mpr ?_⟩
  refine ⟨p,?_,fun s hs w => least s hs (fun i => by rw [eq]; exact w i)⟩
  intro i
  have z := sel f v h.1 i (fun j => by rw [eq,eq,sub_self,sub_self])
  have p' : 0 ≤ (D + principal f) (p i) := v _
  exact fun l => Finsupp.mem_support_iff.mp l (by omega)

omit [MetricSpace X] in
theorem onesRequest (p : Fin k ↪ X) :
    requests p (fun _ => 1) = tupleDiv p := by
  simp only [requests,tupleDiv,point,Nat.cast_one]

end TropicalRR.After026
