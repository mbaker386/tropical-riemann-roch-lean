module
public import TropicalRR.Phase07.OpenData
public import TropicalRR.Phase06.PointDual

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open After026 After036

def relabel {Y : Type v} (f : X → Y) : Free X →ₗ[T] Free Y :=
  extend fun x => generator (f x)

theorem labelGen {Y : Type v} (f : X → Y) (x : X) :
    relabel f (generator x) = generator (f x) := genValue _ _

theorem relabelComp {Y : Type v} {Z : Type w} (f : X → Y) (g : Y → Z) :
    (relabel g).comp (relabel f) = relabel (g ∘ f) := by
  apply freeExt
  intro x
  rw [LinearMap.comp_apply,labelGen,labelGen,labelGen,Function.comp_apply]

theorem quotientMap {M : Type u} [AddCommMonoid M] [Module T M]
    {N : Type v} [AddCommMonoid N] [Module T N] {R : M → M → Prop} {P : N → N → Prop}
    (f : M →ₗ[T] N) (h : ∀ x y, R x y → P (f x) (f y)) :
    ∃ k : (generated R).Quotient →ₗ[T] (generated P).Quotient,
      ∀ x, k (projection (generated R) x) = projection (generated P) (f x) := by
  let a := (projection (generated P)).comp f
  have eq (x y) (e : R x y) : a x = a y :=
    Quotient.sound (s := (generated P).toSetoid) (fun _ w => w _ _ (h _ _ e))
  obtain ⟨k,b,_⟩ := (presentationUniversal _ R _ a).mp eq
  exact ⟨k,LinearMap.congr_fun b⟩

theorem sepMap {M : Type u} [AddCommMonoid M] [Module T M]
    {N : Type v} [AddCommMonoid N] [Module T N] (f : M →ₗ[T] N) :
    ∃ k : (separation M).Quotient →ₗ[T] (separation N).Quotient,
      ∀ x, k (projection (separation M) x) = projection (separation N) (f x) := by
  obtain ⟨k,b,_⟩ := (separationUniversal M).2.2 _ (separationUniversal.{v,0} N).1
    ((projection (separation N)).comp f)
  exact ⟨k,LinearMap.congr_fun b⟩

variable [MetricSpace X] (D : Divisor X)

theorem includePair (U V : Domain X) (h : U.val ⊆ V.val)
    (x y : Free U.val) (e : openPair D U x y) :
    openPair D V (relabel (Set.inclusion h) x) (relabel (Set.inclusion h) y) := by
  obtain ⟨S,n,d,k,a,b⟩ := e
  refine ⟨S,n,d.trans h,k,?_,?_⟩
  · change ((relabel (Subtype.val : V.val → X)).comp (relabel (Set.inclusion h))) x = _
    rw [relabelComp]
    exact a
  change ((relabel (Subtype.val : V.val → X)).comp (relabel (Set.inclusion h))) y = _
  rw [relabelComp]
  exact b

theorem openPush (U V : Domain X) (h : U.val ⊆ V.val) :
    ∃ f : OpenQ D U →ₗ[T] OpenQ D V, ∀ x : U.val,
      f (openPoint D U x) = openPoint D V ⟨x.val,h x.property⟩ := by
  obtain ⟨f,k⟩ := quotientMap _ (includePair D U V h)
  exact ⟨f,fun x => (k (generator x)).trans
    (congrArg (projection (generated (openPair D V))) (labelGen (Set.inclusion h) x))⟩

theorem openExt (U : Domain X) {N : Type v} [AddCommMonoid N] [Module T N]
    {a b : OpenQ D U →ₗ[T] N} (h : ∀ x, a (openPoint D U x) = b (openPoint D U x)) :
    a = b := compInjective _ a b (freeExt h)

theorem covariance :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    ∃ (a : ∀ U V : Domain X, U.val ⊆ V.val → (OpenQ D U →ₗ[T] OpenQ D V))
      (b : ∀ U V : Domain X, U.val ⊆ V.val → (OpenH1 D U →ₗ[T] OpenH1 D V)),
      (∀ U V h, ∀ x : U.val, a U V h (openPoint D U x) = openPoint D V ⟨x.val,h x.property⟩) ∧
      (∀ U V h x, b U V h (projection (separation (OpenQ D U)) x) =
        projection (separation (OpenQ D V)) (a U V h x)) ∧
      (∀ U, a U U (Subset.refl _) = LinearMap.id ∧ b U U (Subset.refl _) = LinearMap.id) ∧
      (∀ U V W h i, (a V W i).comp (a U V h) = a U W (Subset.trans h i) ∧
        (b V W i).comp (b U V h) = b U W (Subset.trans h i)) := by
  intro Y _ _ D
  choose f hf using openPush D
  choose k hk using fun U V h => sepMap (f U V h)
  have id (U : Domain Y) : f U U (Subset.refl _) = LinearMap.id :=
    openExt D U (fun x => hf U U _ x)
  have comp (U V W : Domain Y) (h : U.val ⊆ V.val) (i : V.val ⊆ W.val) :
      (f V W i).comp (f U V h) = f U W (Subset.trans h i) := by
    apply openExt
    intro x
    rw [LinearMap.comp_apply,hf,hf,hf]
  refine ⟨f,k,hf,hk,fun U => ⟨id U,?_⟩,fun U V W h i => ⟨comp U V W h i,?_⟩⟩
  · apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := hasRepresentative (separation (OpenQ D U)) y
    rw [hk,id,LinearMap.id_apply,LinearMap.id_apply]
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hasRepresentative (separation (OpenQ D U)) y
  rw [LinearMap.comp_apply,hk,hk,hk,← comp U V W h i,LinearMap.comp_apply]

end TropicalRR.After044
