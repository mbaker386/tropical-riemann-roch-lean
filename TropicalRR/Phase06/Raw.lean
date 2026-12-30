module
public import TropicalRR.Stars
public import TropicalRR.Phase05.Order

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

theorem freeZero (a b : Free X) : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  have left : ∀ x y : Free X, x + y = 0 → x = 0 := by
    intro x y e
    ext i
    change x i = (0 : T)
    have h : x i + y i = 0 := DFunLike.congr_fun e i
    exact le_antisymm (MinTropical.le_zero _) (h ▸ (show x i + y i ≤ x i from min_le_left _ _))
  exact ⟨fun e => ⟨left a b e,left b a ((add_comm _ _).trans e)⟩,
    fun ⟨u,v⟩ => by rw [u,v,zero_add]⟩

theorem finiteSmulZero {V : Type v} [AddCommMonoid V] [Module T V] (r : ℝ) (a : V) :
    scalar r • a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,smul_zero]⟩
  have p := congrArg (fun v : V => scalar (-r) • v) h
  simpa only [smul_smul,scalarProd,neg_add_cancel,scalarZero,one_smul,smul_zero] using p

def zeroCon (X : Type u) : ModuleCon T (Free X) where
  r a b := a = 0 ↔ b = 0
  iseqv := ⟨fun _ => Iff.rfl,Iff.symm,Iff.trans⟩
  add' := by
    intro a b c d p q
    exact (freeZero _ _).trans ((and_congr p q).trans (freeZero _ _).symm)
  smul := by
    intro s a b h
    rcases scalarCases s with rfl|⟨r,rfl⟩
    · simp
    exact (finiteSmulZero _ _).trans (h.trans (finiteSmulZero _ _).symm)

theorem genNe (x : X) : generator x ≠ 0 := by
  intro e
  have p := DFunLike.congr_fun e x
  simp [generator] at p

theorem termNe [MetricSpace X] {D : Divisor X} (S : Star D) (n : Fin S.n → ℤ) :
    endpointTerm S n ≠ 0 := by
  intro h
  let i : Fin S.n := ⟨0,S.pos⟩
  unfold endpointTerm at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h
  exact genNe _ ((finiteSmulZero _ _).mp ((freeZero _ _).mp h).2)

theorem rawNonzero :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
    ∀ (D : Divisor X) (x : X), rawPoint D x ≠ 0 := by
  intro X _ _ D x h
  have e : (starCon D).r (generator x) 0 :=
    Quotient.exact (s := (starCon D).toSetoid) h
  apply genNe x
  apply (e (zeroCon X) ?_).mpr rfl
  rintro _ _ ⟨S,n,_,rfl,rfl⟩
  exact ⟨fun e => ((freeZero _ _).mp e).2,fun e => (termNe S n e).elim⟩

end TropicalRR.After036
