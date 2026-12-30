module
public import TropicalRR.Phase07.Kernel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open TropicalRR.Interval After026
variable [MetricSpace X] {D : Divisor X} {S : Star D}

theorem chordShift {g : ℝ → ℝ} {L : ℝ} (p : 0 < L) (h : IntegralPL L g)
    (k : ConcaveOn ℝ (Icc 0 L) g) (m : ℤ) :
    ∃ b : ℝ, ∀ t ∈ Icc 0 L, b + m*t ≤ g t := by
  let a := secant L (g 0) (g L)
  let d := min (a-m) 0
  refine ⟨g 0 + d*L,fun t ht => ?_⟩
  have v : g 0 + a*t ≤ g t := I01.chord p ⟨rfl,rfl,h,k⟩ ht
  have w := mul_le_mul_of_nonpos_left ht.2 (show d ≤ 0 from min_le_right _ _)
  have u := mul_le_mul_of_nonneg_right (show d ≤ a-m from min_le_left _ _) ht.1
  linarith

theorem belowFirst {f : X → ℝ} {m : Fin S.n → ℤ}
    (w : ∀ i, ∀ t ∈ (S.arm i).dom, f ((S.arm i).run t) = 0 + (m i : ℝ)*t)
    {p : (S.region → T) × T} (h : p ∈ S.pairModule) :
    ∃ b : ℝ, ∀ x : S.region, scalar (b + f x.val) ≤ p.1 x := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,n,k,_,e,_⟩ := hx
    choose b hb using fun i => chordShift (S.arm i).pos (k i).2.1 (k i).2.2 (m i)
    obtain ⟨c,hc⟩ := (finite_range b).bddBelow
    refine ⟨c,fun y => ?_⟩
    rw [e]
    apply scalarLe.mpr
    obtain ⟨i,t,ht,eq⟩ := y.property
    rw [← eq,w i _ ht,zero_add]
    exact le_trans (add_le_add (hc ⟨i,rfl⟩) le_rfl) (hb i t ht)
  | zero => exact ⟨0,fun _ => MinTropical.le_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,l⟩ := hx
    obtain ⟨b,r⟩ := hy
    refine ⟨min a b,fun z => ?_⟩
    exact le_min ((scalarLe.mpr (add_le_add (min_le_left _ _) le_rfl)).trans (l z))
      ((scalarLe.mpr (add_le_add (min_le_right _ _) le_rfl)).trans (r z))
  | smul t x _ hx =>
    rcases scalarCases t with rfl|⟨a,rfl⟩
    · rw [zero_smul]
      exact ⟨0,fun _ => MinTropical.le_zero _⟩
    obtain ⟨b,l⟩ := hx
    exact ⟨a+b,fun z => by rw [add_assoc,← scalarProd]; exact (multOrder a).mpr (l z)⟩

theorem commonRegular (p q : S.pairModule) (h : S.rho p = S.rho q) :
    ∃ k : S.pairModule, S.rho k = 0 ∧ k + p = k + q := by
  obtain ⟨m,e⟩ := allocate S (D S.center)
  obtain ⟨f,_,u,w⟩ := pasteArms S m 0
  obtain ⟨a,l⟩ := belowFirst w p.property
  obtain ⟨b,r⟩ := belowFirst w q.property
  let z := S.restrict (tropicalize (fun x => min a b + f x))
  have reg : z ∈ S.regular := .inr ⟨_,m,translateData u _,e.le,rfl⟩
  have left : z + p.val.1 = z := addsIff.mpr fun x =>
    (scalarLe.mpr (add_le_add (min_le_left _ _) le_rfl)).trans (l x)
  have right : z + q.val.1 = z := addsIff.mpr fun x =>
    (scalarLe.mpr (add_le_add (min_le_right _ _) le_rfl)).trans (r x)
  exact ⟨⟨_,(regularIff S _).mpr reg⟩,rfl,Subtype.ext (Prod.ext (left.trans right.symm)
    (congrArg ((0:T) + ·) h))⟩

theorem localExactness :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ (D : Divisor X) (S : Star D),
    Function.Surjective S.rho ∧
    (∀ h, (h,(0 : T)) ∈ S.pairModule ↔ h ∈ S.regular) ∧
    (∀ a : S.pairModule, S.delete a = S.keep a ↔ S.rho a = 0) ∧
    ∀ (V : Type v) [AddCommMonoid V] [Module T V] (m : S.pairModule →ₗ[T] V),
      (∀ a, S.rho a = 0 → m a = 0) → ∃! r : T →ₗ[T] V, r.comp S.rho = m := by
  intro Y _ _ E S
  refine ⟨ontoPrincipal S,regularIff S,equalizer S,?_⟩
  intro V _ _ m van
  have fiber (p q : S.pairModule) (h : S.rho p = S.rho q) : m p = m q := by
    obtain ⟨k,a,b⟩ := commonRegular p q h
    have e := congrArg m b
    rwa [map_add,map_add,van k a,zero_add,zero_add] at e
  obtain ⟨p,h⟩ := ontoPrincipal S 1
  let r : T →ₗ[T] V := LinearMap.id.smulRight (m p)
  have comp : r.comp S.rho = m := by
    apply LinearMap.ext
    intro q
    change S.rho q • m p = m q
    rw [← map_smul]
    exact fiber _ _ (by rw [map_smul,h,smul_eq_mul,mul_one])
  refine ⟨r,comp,fun f eq => ?_⟩
  apply LinearMap.ext
  intro t
  obtain ⟨q,rfl⟩ := ontoPrincipal S t
  exact LinearMap.congr_fun (eq.trans comp.symm) q

end TropicalRR.After044
