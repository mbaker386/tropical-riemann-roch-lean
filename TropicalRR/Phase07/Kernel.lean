module
public import TropicalRR.Phase07.Regular
public import TropicalRR.Phase06.Retain

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open After026 After036
variable [MetricSpace X] {D : Divisor X}

theorem tipSum (S : Star D) (p : S.pairModule) :
    S.delete p = ∑ i, p.val.1 (S.tip i) • generator (S.arm i).dst := by
  rw [Star.delete,LinearMap.sum_apply]
  rfl

theorem keepFormula (S : Star D) (p : S.pairModule) :
    S.keep p = S.delete p + S.rho p • generator S.center := rfl

theorem equalizer (S : Star D) (p : S.pairModule) : S.delete p = S.keep p ↔ S.rho p = 0 := by
  have e : S.delete p S.center = 0 := by
    rw [tipSum,Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.smul_apply,generator,Finsupp.single_eq_of_ne (tipNe S i).symm,smul_zero]
  rw [keepFormula]
  constructor
  · intro k
    have h := congrArg (fun r : Free X => r S.center) k
    simp only [Finsupp.add_apply,e,Finsupp.smul_apply,generator,Finsupp.single_eq_same,
      smul_eq_mul,mul_one,zero_add] at h
    exact h.symm
  intro h
  rw [h,zero_smul,add_zero]

def insertRegular (S : Star D) : regularModule S →ₗ[T] S.pairModule where
  toFun f := ⟨(f.val,0),(regularIff S _).mpr f.property⟩
  map_add' _ _ := Subtype.ext (Prod.ext rfl (zero_add _).symm)
  map_smul' a _ := Subtype.ext (Prod.ext rfl (smul_zero a).symm)

theorem regularKernel :
  ∀ {X : Type u} [MetricSpace X] (D : Divisor X) (S : Star D),
    ∃ R : Submodule T (S.region → T), (R : Set _) = S.regular ∧
      ∃ i : R →ₗ[T] S.pairModule, Function.Injective i ∧ (∀ f, (i f).val = (f.val,0)) ∧
        LinearMap.range i = LinearMap.ker S.rho ∧
        (∀ a, S.delete a = S.keep a ↔ a ∈ LinearMap.range i) := by
  intro Y _ E S
  have ker : LinearMap.range (insertRegular S) = LinearMap.ker S.rho := by
    ext p
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    intro h
    exact ⟨⟨_,zeroSecond p.property h⟩,Subtype.ext (Prod.ext rfl h.symm)⟩
  refine ⟨regularModule S,rfl,insertRegular S,?_,fun _ => rfl,ker,fun p => ?_⟩
  · intro a b e
    exact Subtype.ext (congrArg (fun x : S.pairModule => x.val.1) e)
  rw [ker,LinearMap.mem_ker,equalizer]

theorem allocate (S : Star D) (z : ℤ) : ∃ n : Fin S.n → ℤ, (∑ i, n i) = z := by
  let j : Fin S.n := ⟨0,S.pos⟩
  exact ⟨fun i => if i = j then z else 0,by simp⟩

theorem poleData :
  ∀ {X : Type u} [MetricSpace X] (D : Divisor X) (S : Star D) (n : Fin S.n → ℤ)
    (b : ℝ), (∑ i, n i) = D S.center + 1 →
    ∃ f : X → ℝ, f S.center = b ∧ S.localData f n ∧
      (∀ i, ∀ t ∈ (S.arm i).dom, f ((S.arm i).run t) = b + (n i : ℝ) * t) ∧
      (S.restrict (tropicalize f),scalar b) ∈ S.pairs := by
  intro Y _ E S n b e
  obtain ⟨f,k,h,v⟩ := pasteArms S n b
  exact ⟨f,k,h,v,f,n,h,e.le,rfl,by simp [e,k]⟩

theorem ontoPrincipal (S : Star D) : Function.Surjective S.rho := by
  intro t
  rcases scalarCases t with rfl|⟨a,rfl⟩
  · exact ⟨0,map_zero _⟩
  obtain ⟨n,e⟩ := allocate S (D S.center+1)
  obtain ⟨f,_,_,_,m⟩ := poleData D S n a e
  exact ⟨⟨_,Submodule.subset_span m⟩,rfl⟩

end TropicalRR.After044
