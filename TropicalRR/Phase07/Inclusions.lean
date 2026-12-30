module
public import TropicalRR.Phase07.Constants
public import TropicalRR.Phase06.TailRaw

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo After026 After036

theorem identifyConstants {Y : Type v} (p : X)
    {R : Submodule T (X → T)} {S : Submodule T (Y → T)}
    (r : ∀ f, f ∈ R ↔ ∃ t : T, ∀ x, f x = t)
    (s : ∀ f, f ∈ S ↔ ∃ t : T, ∀ y, f y = t) (q : Y) :
    ∃ a : R ≃ₗ[T] S, ∀ f y, (a f).val y = f.val p := by
  let a : R →ₗ[T] S := {
    toFun f := ⟨fun _ => f.val p,(s _).mpr ⟨f.val p,fun _ => rfl⟩⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have inj : Function.Injective a := by
    intro f g e
    have k : f.val p = g.val p := congrArg (fun x : S => x.val q) e
    obtain ⟨u,h⟩ := (r _).mp f.property
    obtain ⟨v,b⟩ := (r _).mp g.property
    rw [h,b] at k
    exact Subtype.ext (funext fun x => (h x).trans (k.trans (b x).symm))
  have onto : Function.Surjective a := by
    intro f
    obtain ⟨u,h⟩ := (s _).mp f.property
    exact ⟨⟨fun _ => u,(r _).mpr ⟨u,fun _ => rfl⟩⟩,Subtype.ext (funext fun x => (h x).symm)⟩
  exact ⟨LinearEquiv.ofBijective a ⟨inj,onto⟩,fun _ _ => rfl⟩

theorem markedInclusions :
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (_g : IsMetricGraph X) (h : IsMetricGraph Y) (c : Chart X) (a l : Chart Y),
    After026.UnitInterval c → After036.TailAndCircle a l →
    let D := point c.src
    let E := point a.src
    h0 (0 : Divisor X) = 1 ∧ h1 (0 : Divisor X) = 0 ∧ h0 D = 2 ∧ h1 D = 0 ∧
    h0 (0 : Divisor Y) = 1 ∧ h1 (0 : Divisor Y) = 1 ∧ h0 E = 1 ∧ h1 E = 0 ∧
    (∃ f : RationalFunction Y, (∀ t ∈ a.dom, f.val (a.run t) = t) ∧
      (∀ x ∈ l.closedArc, f.val x = 1) ∧
      canonical h = point a.dst - E ∧ point a.dst - E = principal f) ∧
    ∃ (R₀ R : Submodule T (X → T)) (S₀ S : Submodule T (Y → T)),
      (R₀ : Set (X → T)) = H0 0 ∧ (R : Set (X → T)) = H0 D ∧ (S₀ : Set (Y → T)) = H0 0 ∧ (S : Set (Y → T)) = H0 E ∧
      (∀ f, f ∈ R₀ ↔ ∃ t : T, ∀ x, f x = t) ∧ (∀ f, f ∈ S₀ ↔ ∃ t : T, ∀ x, f x = t) ∧
      ∃ (i : R₀ < R) (j : S₀ < S) (φ₀ : R₀ ≃ₗ[T] S₀) (φ : R ≃ₗ[T] S),
        (∀ x, φ (Submodule.inclusion i.le x) = Submodule.inclusion j.le (φ₀ x)) ∧
        (∀ (N : Type w) [AddCommMonoid N] [Module T N] (f : R →ₗ[T] N),
          LinearMap.ker f ≠ LinearMap.range (Submodule.inclusion i.le)) ∧
        (∀ (N : Type w) [AddCommMonoid N] [Module T N] (f : S →ₗ[T] N),
          LinearMap.ker f ≠ LinearMap.range (Submodule.inclusion j.le)) := by
  intro Z Y _ _ g h c a l p q D E
  obtain ⟨u,v,x,y⟩ := intervalDimensions g p
  obtain ⟨b,d,e,k,f⟩ := tailDimensions h q
  obtain ⟨R₀,r₀,_⟩ := sectionModule g 0
  obtain ⟨S₀,s₀,_⟩ := sectionModule h 0
  obtain ⟨R,r,_⟩ := sectionModule g D
  obtain ⟨S,s,_⟩ := sectionModule h E
  have sr (z) : z ∈ R₀ ↔ ∃ t : T, ∀ x, z x = t :=
    (show z ∈ R₀ ↔ z ∈ H0 0 by rw [← r₀]; rfl).trans (constantMembership g z)
  have ss (z) : z ∈ S₀ ↔ ∃ t : T, ∀ x, z x = t :=
    (show z ∈ S₀ ↔ z ∈ H0 0 by rw [← s₀]; rfl).trans (constantMembership h z)
  refine ⟨u,v,x,y,b,d,e,k,f,R₀,R,S₀,S,r₀,r,s₀,s,sr,ss,?_⟩
  obtain ⟨z,t,hz⟩ := coordinateExists g c p
  obtain ⟨w,_,o,_,hw⟩ := tailCoordinate h q
  have i : R₀ < R := properConstants g t hz r₀ r
  have j : S₀ < S := properConstants h o hw s₀ s
  obtain ⟨φ₀,A⟩ := identifyConstants c.src sr ss a.src
  obtain ⟨φ,B⟩ := tailEquiv g h p q r s
  refine ⟨i,j,φ₀,φ,?_,notKernel g r₀ r i,notKernel h s₀ s j⟩
  intro z
  apply Subtype.ext
  funext x
  change (φ (Submodule.inclusion i.le z)).val x = (φ₀ z).val x
  rw [A]
  obtain ⟨t,ht⟩ := (sr _).mp z.property
  rcases tailCover (tailShape q) x with ⟨u,hu,rfl⟩|hl
  · rw [(B _).1 _ ((commonDomain p q).symm ▸ hu)]
    exact (ht _).trans (ht _).symm
  rw [(B _).2 _ hl]
  exact (ht _).trans (ht _).symm

theorem concreteInclusions :
  ∃ (Y : Type) (_m : MetricSpace Y) (_g : IsMetricGraph (Icc (0:ℝ) 1))
    (h : IsMetricGraph Y) (c : Chart (Icc (0:ℝ) 1)) (a l : Chart Y),
    After026.UnitInterval c ∧ After036.TailAndCircle a l ∧
    (∀ t ∈ c.dom, (c.run t).val = t) ∧
    let D := point c.src
    let E := point a.src
    h0 (0 : Divisor (Icc (0:ℝ) 1)) = 1 ∧ h1 (0 : Divisor (Icc (0:ℝ) 1)) = 0 ∧ h0 D = 2 ∧ h1 D = 0 ∧
    h0 (0 : Divisor Y) = 1 ∧ h1 (0 : Divisor Y) = 1 ∧ h0 E = 1 ∧ h1 E = 0 ∧
    (∃ f : RationalFunction Y, (∀ t ∈ a.dom, f.val (a.run t) = t) ∧
      (∀ x ∈ l.closedArc, f.val x = 1) ∧
      canonical h = point a.dst - E ∧ point a.dst - E = principal f) ∧
    ∃ (R₀ R : Submodule T ((Icc (0:ℝ) 1) → T)) (S₀ S : Submodule T (Y → T)),
      (R₀ : Set ((Icc (0:ℝ) 1) → T)) = H0 0 ∧ (R : Set ((Icc (0:ℝ) 1) → T)) = H0 D ∧ (S₀ : Set (Y → T)) = H0 0 ∧ (S : Set (Y → T)) = H0 E ∧
      (∀ f, f ∈ R₀ ↔ ∃ t : T, ∀ x, f x = t) ∧ (∀ f, f ∈ S₀ ↔ ∃ t : T, ∀ x, f x = t) ∧
      ∃ (i : R₀ < R) (j : S₀ < S) (φ₀ : R₀ ≃ₗ[T] S₀) (φ : R ≃ₗ[T] S),
        (∀ x, φ (Submodule.inclusion i.le x) = Submodule.inclusion j.le (φ₀ x)) ∧
        (∀ (N : Type w) [AddCommMonoid N] [Module T N] (f : R →ₗ[T] N),
          LinearMap.ker f ≠ LinearMap.range (Submodule.inclusion i.le)) ∧
        (∀ (N : Type w) [AddCommMonoid N] [Module T N] (f : S →ₗ[T] N),
          LinearMap.ker f ≠ LinearMap.range (Submodule.inclusion j.le)) := by
  obtain ⟨c,g,p,u,_⟩ := intervalInstance
  obtain ⟨W,m,h,a,l,q⟩ := concreteTail
  exact ⟨W,m,g,h,c,a,l,p,q,u,markedInclusions g h c a l p q⟩

end TropicalRR.After044
