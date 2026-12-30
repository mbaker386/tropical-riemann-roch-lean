module
public import TropicalRR.Phase08.LocalPairing
public import TropicalRR.Phase07.Coequalizer
public import TropicalRR.Phase07.Neighborhood
public import TropicalRR.Phase06.Scalar

/-! Descent of the point assignment, recovery by scalar duality and gluing. -/
@[expose] public section
noncomputable section
namespace TropicalRR
open After026 After036 After044 Set
universe u

theorem separatedScalars : IsSeparated T := by
  intro a b h
  exact LinearMap.congr_fun h (LinearMap.id : T →ₗ[T] T)

theorem regularDescent :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X)
    (D : Divisor X) (w : X → T),
    (∀ S : Star D, S.restrict w ∈ S.regular) →
    ∃! ℓ : Dual (H1 (canonical g - D)),
      ∀ x, ℓ (pointClass (canonical g - D) x) = w x := by
  intro Y _ g D w h
  obtain ⟨ℓ,e,uniq⟩ := ((coequalizers g (canonical g - D)).2.2.2 T (extend w)
    (regularEqualizes g D w h)).2 separatedScalars
  refine ⟨ℓ,fun x => (LinearMap.congr_fun e (generator x)).trans (genValue w x),?_⟩
  intro k hk
  apply uniq
  apply freeExt
  intro x
  rw [genValue]
  exact hk x

theorem allStarsSection :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
    ∀ (D : Divisor X) (w : X → T),
    (∀ S : Star D, S.restrict w ∈ S.regular) → w ∈ H0 D := by
  intro Y _ g D w h
  obtain ⟨ℓ,e,_⟩ := regularDescent g D w h
  have r : w ∈ Set.range (pointEvaluation (canonical g - D)) := ⟨ℓ,funext e⟩
  rw [dualImage g,sub_sub_cancel] at r
  exact r

theorem gluingViaDuality :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    (∀ f ∈ H0 D, ∀ S : Star D, S.restrict f ∈ S.regular) ∧
    ∀ F : ∀ S : Star D, S.region → T, (∀ S, F S ∈ S.regular) →
      (∀ S U, ∀ (x : S.region) (y : U.region), x.val = y.val → F S x = F U y) →
      ∃! f, f ∈ H0 D ∧ ∀ S, S.restrict f = F S := by
  intro Y _ g E
  refine ⟨fun f h => restrictSection g f h,?_⟩
  intro F reg agree
  choose U _ inside using centralStar g E
  have atU (x : Y) : x ∈ (U x).region := interior_subset (inside x)
  let w : Y → T := fun x => F (U x) ⟨x,atU x⟩
  have all (S : Star E) : S.restrict w = F S :=
    funext fun x => agree (U x.val) S ⟨x.val,atU x.val⟩ x rfl
  refine ⟨w,⟨allStarsSection g E w ?_,all⟩,?_⟩
  · intro S
    rw [all S]
    exact reg S
  intro s h
  exact funext fun x => congrFun (h.2 (U x)) ⟨x,atU x⟩

end TropicalRR
