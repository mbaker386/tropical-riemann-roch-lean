module
public import TropicalRR.Phase07.ArmMinimum

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open TropicalRR.Interval After026
variable [MetricSpace X] {D : Divisor X} {S : Star D}

theorem translateData {f : X → ℝ} {m : Fin S.n → ℤ} (p : S.localData f m) (a : ℝ) :
    S.localData (fun x => a + f x) m := by
  intro i
  obtain ⟨⟨r,h,l,b⟩,⟨q,n,e⟩,k⟩ := p i
  refine ⟨⟨r,h,l,fun t ht => ?_⟩,⟨q,n,?_⟩,(concaveOn_const a k.1).add k⟩
  · exact (congrArg (a + ·) (b t ht)).trans (add_assoc _ _ _).symm
  intro j s hs
  exact (congrArg (a + ·) (e j s hs)).trans (add_assoc _ _ _).symm

theorem minRegular {f g : X → ℝ} {m n : Fin S.n → ℤ} (h : S.localData f m)
    (k : S.localData g n) (a : (∑ i, m i) ≤ D S.center) (b : (∑ i, n i) ≤ D S.center) :
    S.restrict (tropicalize f) + S.restrict (tropicalize g) ∈ S.regular := by
  let w := fun x => min (f x) (g x)
  let r := fun i => I01.rightVal (S.arm i).len (w ∘ (S.arm i).run) 0
  have p : S.localData w r := by
    intro i
    obtain ⟨_,pf,cf⟩ := h i
    obtain ⟨_,pg,cg⟩ := k i
    have pl : IntegralPL (S.arm i).len (w ∘ (S.arm i).run) := minPieces (S.arm i).pos pf pg
    exact ⟨armOut pl,pl,minConcavity cf cg⟩
  refine .inr ⟨w,r,p,?_,funext fun x => scalarSum _ _⟩
  rcases le_total (f S.center) (g S.center) with u|u
  · refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) a
    exact slopeLe (fun x => min_le_left _ _) (by rw [(S.directions.1 i).2]; exact min_eq_left u)
      (p i).1 (h i).1
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) b
  exact slopeLe (fun x => min_le_right _ _) (by rw [(S.directions.1 i).2]; exact min_eq_right u)
    (p i).1 (k i).1

def regularModule (S : Star D) : Submodule T (S.region → T) where
  carrier := S.regular
  zero_mem' := .inl rfl
  add_mem' := by
    intro x y u v
    rcases u with rfl|⟨f,m,p,a,rfl⟩
    · rwa [zero_add]
    rcases v with rfl|⟨g,n,q,b,rfl⟩
    · rw [add_zero]
      exact .inr ⟨f,m,p,a,rfl⟩
    exact minRegular p q a b
  smul_mem' := by
    intro t x u
    rcases scalarCases t with rfl|⟨b,rfl⟩
    · exact .inl (zero_smul _ _)
    rcases u with rfl|⟨f,m,p,a,rfl⟩
    · exact .inl (smul_zero _)
    exact .inr ⟨_,m,translateData p b,a,funext fun y => scalarProd _ _⟩

theorem zeroSecond {p : (S.region → T) × T} (h : p ∈ S.pairModule) (e : p.2 = 0) :
    p.1 ∈ S.regular := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,m,l,u,a,b⟩ := hx
    rw [a]
    split at b
    · exact (scalarNe _ (b.symm.trans e)).elim
    exact .inr ⟨_,_,l,by omega,rfl⟩
  | zero => exact .inl rfl
  | add x y _ _ hx hy =>
    change x.2 + y.2 = 0 at e
    have left : x.2 = 0 := le_antisymm (MinTropical.le_zero _) (e ▸
      (show x.2 + y.2 ≤ x.2 from min_le_left _ _))
    rw [left,zero_add] at e
    exact (regularModule S).add_mem (hx left) (hy e)
  | smul t x _ hx =>
    by_cases z : t = 0
    · rw [z,zero_smul]
      exact .inl rfl
    have k : x.2 = 0 := (mul_eq_zero.mp (show t * x.2 = 0 from e)).resolve_left z
    exact (regularModule S).smul_mem _ (hx k)

theorem regularIff (S : Star D) (f : S.region → T) :
    (f,(0:T)) ∈ S.pairModule ↔ f ∈ S.regular := by
  refine ⟨fun h => zeroSecond h rfl,?_⟩
  rintro (rfl|⟨g,m,p,l,rfl⟩)
  · exact S.pairModule.zero_mem
  exact Submodule.subset_span ⟨g,m,p,by omega,rfl,(ite_eq_right (by omega)).symm⟩

end TropicalRR.After044
