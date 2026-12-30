module
public import TropicalRR.Phase06.Trace

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {D : Divisor X} {R : Submodule T (X → T)}

theorem evaluationSpan (g : IsMetricGraph X) (E : Divisor X) (e : (↑R : Set (X → T)) = H0 E)
    (l : Dual R) : ∃ c : Free X, extend (evaluation R) c = l := by
  by_cases p : EmptySystem E
  · have h (s : R) : s = 0 := by
      rcases e.subset s.property with z|⟨k,a,_⟩
      · exact Subtype.ext z
      exact (p ⟨k,a⟩).elim
    exact ⟨0,by rw [map_zero]; exact LinearMap.ext fun s => by rw [h s,map_zero,map_zero]⟩
  exact (normalForm g E p R e).2.2 l

theorem rightDuality (g : IsMetricGraph X) (e : (↑R : Set (X → T)) = H0 (canonical g - D))
    (L : R ≃ₗ[T] Dual (H1 D)) (atPoint : ∀ f x, L f (pointClass D x) = f.val x) :
    ∃ B : H1 D ≃ₗ[T] Dual R,
      (∀ a f, B a f = L f a) ∧ ∀ x, B (pointClass D x) = evaluation R x := by
  let b : H1 D →ₗ[T] Dual R := L.toLinearMap.flip
  have single (x : X) : b (pointClass D x) = evaluation R x :=
    LinearMap.ext fun f => atPoint f x
  have inj : Function.Injective b := by
    intro a c h
    apply testH1 (D := D)
    intro l
    obtain ⟨f,rfl⟩ := L.surjective l
    exact LinearMap.congr_fun h f
  have onto : Function.Surjective b := by
    intro l
    obtain ⟨c,rfl⟩ := evaluationSpan g _ e l
    refine ⟨extend (pointClass D) c,?_⟩
    change (b.comp (extend (pointClass D))) c = _
    rw [extendComp,show (fun x => b (pointClass D x)) = evaluation R from funext single]
  exact ⟨LinearEquiv.ofBijective b ⟨inj,onto⟩,fun _ _ => rfl,single⟩

theorem dualEvaluation (g : IsMetricGraph X) (B : H1 D ≃ₗ[T] Dual R)
    (w : ∀ x, B (pointClass D x) = evaluation R x) :
    IsEvaluation (doubleEvaluation R) ∧
      ∀ l x, pointEvaluation D (B.dualMap l) x = l (evaluation R x) := by
  have eq (l : Dual (Dual R)) : pointEvaluation D (B.dualMap l) = doubleEvaluation R l :=
    funext fun x => congrArg l (w x)
  refine ⟨⟨?_,?_⟩,fun l => congrFun (eq l)⟩
  · intro a b e
    exact B.dualMap.injective (pointInjective D ((eq a).trans (e.trans (eq b).symm)))
  intro l n x
  rw [← eq]
  exact (pointSolutions g D).1.2 _ (fun k => n (B.dualMap.injective
    (k.trans (map_zero _).symm))) x

theorem serreDuality :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X),
    h1 D = h0 (canonical g - D) ∧
    ∃ R : Submodule T (X → T), (↑R : Set (X → T)) = H0 (canonical g - D) ∧
      IsEvaluation R.subtype ∧ IsEvaluation (pointEvaluation D) ∧
      IsEvaluation (doubleEvaluation R) ∧
      ∃ (mul : R →ₗ[T] H1 D →ₗ[T] H1 (canonical g))
        (tr : H1 (canonical g) ≃ₗ[T] T)
        (left : R ≃ₗ[T] Dual (H1 D)) (right : H1 D ≃ₗ[T] Dual R),
        (∀ f x, mul f (pointClass D x) = f.val x • pointClass (canonical g) x) ∧
        (∀ x, tr (pointClass (canonical g) x) = 1) ∧
        (∀ a x, tr.symm a = a • pointClass (canonical g) x) ∧
        (∀ f α, left f α = tr (mul f α) ∧ right α f = tr (mul f α)) ∧
        (∀ f x, pointEvaluation D (left f) x = f.val x) ∧
        (∀ x, right (pointClass D x) = evaluation R x) ∧
        (∀ Λ x, pointEvaluation D (right.dualMap Λ) x = Λ (evaluation R x)) ∧
        (∀ (A : Finset X) (a : X → T) (f : R),
          tr (mul f (∑ x ∈ A, a x • pointClass D x)) = ∑ x ∈ A, a x * f.val x) := by
  intro X _ g D
  obtain ⟨R,e,i⟩ := sectionModule g (canonical g - D)
  obtain ⟨m,t,p,_,one,inv,single,sum,_⟩ := traceResidue g D R e
  obtain ⟨F,h⟩ := pointEquiv g e
  let L := F.symm
  have value (f : R) (x : X) : L f (pointClass D x) = f.val x := by
    rw [← h]
    exact congrArg (fun u : R => u.val x) (F.apply_symm_apply f)
  obtain ⟨B,flip,w⟩ := rightDuality g e L value
  obtain ⟨j,d⟩ := dualEvaluation g B w
  have residue (f : R) : L f = t.toLinearMap.comp (m f) :=
    classExt (D := D) fun x => (value f x).trans (single f x).symm
  refine ⟨?_,R,e,i,(pointSolutions g D).1,j,m,t,L,B,p,one,inv,?_,value,w,d,sum⟩
  · exact congrArg evaluationDimension (dualImage g D)
  intro f a
  have h := LinearMap.congr_fun (residue f) a
  exact ⟨h,(flip a f).trans h⟩

end TropicalRR.After036
