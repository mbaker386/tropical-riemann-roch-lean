module
public import TropicalRR.Phase07.Fibers
public import TropicalRR.Phase07.PairData
public import TropicalRR.Phase06.PointDual
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open TropicalRR.Interval After026 After036 Geo
variable [MetricSpace X] {D : Divisor X} {S : Star D}

theorem tipBound {f : X → ℝ} {m : Fin S.n → ℤ} (h : S.localData f m) (i : Fin S.n) :
    f (S.arm i).dst ≤ f S.center + (S.arm i).len * (m i : ℝ) := by
  let c := S.arm i
  obtain ⟨⟨r,p,b,a⟩,l,k⟩ := h i
  have q : f c.src + secant c.len (f c.src) (f c.dst) * r ≤ f (c.run r) :=
    I01.chord c.pos (g := f ∘ c.run) ⟨rfl,rfl,l,k⟩ ⟨p.le,b⟩
  rw [a r ⟨p.le,le_rfl⟩] at q
  have le : secant c.len (f c.src) (f c.dst) ≤ (m i:ℝ) :=
    le_of_mul_le_mul_right (le_of_add_le_add_left q) p
  have t := (div_le_iff₀ c.pos).mp le
  rw [← (S.directions.1 i).2,mul_comm]
  exact sub_le_iff_le_add'.mp t

theorem absorbBoundary (p : S.pairModule) {f : X → ℝ} {n : Fin S.n → ℤ}
    (h : S.localData f n) (e : p.val.1 = S.restrict (tropicalize f)) :
    S.delete p + scalar (f S.center) • endpointTerm S n = S.delete p := by
  rw [tipSum,endpointTerm,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul,← add_smul,e,scalarProd]
  exact congrArg (fun a : T => a • generator (S.arm i).dst)
    (MinTropical.add_eq_left (scalarLe.mpr (tipBound h i)))

theorem fromPole (S : Star D) (n : Fin S.n → ℤ) (e : (∑ i, n i) = D S.center + 1) :
    ∃ p : S.pairModule, S.delete p = endpointTerm S n ∧ S.keep p = generator S.center + endpointTerm S n := by
  obtain ⟨f,_,_,l,k⟩ := poleData D S n 0 e
  let p : S.pairModule := ⟨_,Submodule.subset_span k⟩
  have eq : S.delete p = endpointTerm S n := by
    rw [tipSum,endpointTerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change scalar (f ((S.arm i).run (S.arm i).len)) • _ = _
    rw [l i _ (lenDom _),zero_add,mul_comm]
  refine ⟨p,eq,?_⟩
  rw [keepFormula,eq,show S.rho p = scalar 0 from rfl,scalarZero,one_smul,add_comm]

variable {N : Type v} [AddCommMonoid N] [Module T N] {a : Free X →ₗ[T] N}

theorem onGenerator (h : ∀ x y, starPair D x y → a x = a y) (S : Star D)
    (p : S.pairModule) (u : p.val ∈ S.pairs) : a (S.delete p) = a (S.keep p) := by
  obtain ⟨f,n,k,_,e,b⟩ := u
  rw [keepFormula]
  change a _ = a (_ + p.val.2 • _)
  rw [b]
  split
  · rename_i d
    have w := h _ _ ⟨S,n,d,rfl,rfl⟩
    have z := absorbBoundary p k e
    calc
      a (S.delete p) = a (S.delete p + scalar (f S.center) • endpointTerm S n) :=
        congrArg a z.symm
      _ = a (S.delete p + scalar (f S.center) • (generator S.center + endpointTerm S n)) := by
        rw [map_add,map_smul,← w,map_add a (S.delete p),map_smul]
      _ = _ := by rw [smul_add,add_comm (_ • generator _),← add_assoc,z]
  rw [zero_smul,add_zero]

theorem rawCriterion :
  ∀ {X : Type u} [MetricSpace X] (D : Divisor X)
    (N : Type v) [AddCommMonoid N] [Module T N] (a : Free X →ₗ[T] N),
    equalizesAll D a ↔ ∀ x y, starPair D x y → a x = a y := by
  intro Y _ E V _ _ l
  constructor
  · rintro all _ _ ⟨S,n,e,rfl,rfl⟩
    obtain ⟨p,h,k⟩ := fromPole S n e
    rw [← k,← h]
    exact (LinearMap.congr_fun (all S) p).symm
  intro h S
  apply LinearMap.ext
  rintro ⟨x,hx⟩
  induction hx using Submodule.span_induction with
  | mem x u => exact onGenerator h S _ u
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y u v r s =>
    change (l.comp S.delete) (⟨x,u⟩ + ⟨y,v⟩) = (l.comp S.keep) (⟨x,u⟩ + ⟨y,v⟩)
    rw [map_add,map_add,r,s]
  | smul t x u r =>
    change (l.comp S.delete) (t • ⟨x,u⟩) = (l.comp S.keep) (t • ⟨x,u⟩)
    rw [map_smul,map_smul,r]

end TropicalRR.After044
