module
public import TropicalRR.Phase06.StarSums
public import TropicalRR.Phase05.Quotients

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable {V : Type v} [AddCommMonoid V] [Module T V]

theorem genValue (f : X → V) (x : X) : extend f (generator x) = f x := by
  rw [generator,extend,Finsupp.linearCombination_single,one_smul]

theorem freeExt {f g : Free X →ₗ[T] V} (h : ∀ x, f (generator x) = g (generator x)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro x a
  have e : Finsupp.single x a = a • generator x := by
    ext y
    by_cases p : x = y <;> simp [generator,p]
  rw [e,map_smul,map_smul,h]

theorem extendComp (f : X → V) {W : Type w} [AddCommMonoid W] [Module T W]
    (k : V →ₗ[T] W) : k.comp (extend f) = extend (fun x => k (f x)) := by
  apply freeExt
  intro x
  rw [LinearMap.comp_apply,genValue,genValue]

variable [MetricSpace X] {D : Divisor X}

theorem rawExt {f g : Q D →ₗ[T] V} (h : ∀ x, f (rawPoint D x) = g (rawPoint D x)) :
    f = g := compInjective (starCon D) f g (freeExt h)

theorem classExt {f g : H1 D →ₗ[T] V} (h : ∀ x, f (pointClass D x) = g (pointClass D x)) :
    f = g := compInjective (separation (Q D)) f g (rawExt (D := D) h)

theorem pointInjective (D : Divisor X) : Function.Injective (pointEvaluation D) :=
  fun _ _ h => classExt (D := D) (congrFun h)

theorem testH1 {a b : H1 D} (h : ∀ l : Dual (H1 D), l a = l b) : a = b :=
  (separationUniversal.{u,0} (Q D)).1 (LinearMap.ext h)

theorem rawLift (D : Divisor X) (f : X → V) (h : ∀ a b, starPair D a b →
    extend f a = extend f b) : ∃ k : Q D →ₗ[T] V, ∀ x, k (rawPoint D x) = f x := by
  obtain ⟨k,e,_⟩ := (presentationUniversal _ (starPair D) V (extend f)).mp h
  exact ⟨k,fun x => (LinearMap.congr_fun e (generator x)).trans (genValue f x)⟩

theorem classLift (D : Divisor X) (s : IsSeparated V) (f : X → V)
    (h : ∀ a b, starPair D a b → extend f a = extend f b) :
    ∃ k : H1 D →ₗ[T] V, ∀ x, k (pointClass D x) = f x := by
  obtain ⟨k,e⟩ := rawLift D f h
  obtain ⟨l,p,_⟩ := (separationUniversal (Q D)).2.2 V s k
  exact ⟨l,fun x => (LinearMap.congr_fun p (rawPoint D x)).trans (e x)⟩

theorem solutionRelations {w : X → T} (h : ScalarSolution D w) :
    ∀ a b, starPair D a b → extend w a = extend w b := by
  rintro _ _ ⟨S,n,e,rfl,rfl⟩
  rw [map_add,genValue,add_comm,MinTropical.add_eq_left (h S n e.le)]

theorem scalarImage (g : IsMetricGraph X) (D : Divisor X) (w : X → T) :
    w ∈ range (pointEvaluation D) ↔ ScalarSolution D w := by
  constructor
  · rintro ⟨l,rfl⟩ S n h
    let L := l.comp (projection (separation (Q D)))
    have e : L.comp (projection (starCon D)) = extend (pointEvaluation D l) := by
      apply freeExt
      intro x
      rw [genValue]
      rfl
    rw [← e,LinearMap.comp_apply,← MinTropical.add_eq_left_iff,add_comm]
    change L (rawPoint D S.center) + L _ = _
    rw [← map_add,smallerSum g D S n h]
  intro h
  obtain ⟨k,e⟩ := rawLift D w (solutionRelations h)
  obtain ⟨l,p,_⟩ := dualDescends k
  exact ⟨l,funext fun x => (LinearMap.congr_fun p (rawPoint D x)).trans (e x)⟩

theorem endpointEval (w : X → T) (S : Star D) (n : Fin S.n → ℤ) :
    extend w (endpointTerm S n) =
      ∑ i, scalar ((S.arm i).len * (n i : ℝ)) * w (S.arm i).dst := by
  simp only [endpointTerm,map_sum,map_smul,genValue,smul_eq_mul]

end TropicalRR.After036
