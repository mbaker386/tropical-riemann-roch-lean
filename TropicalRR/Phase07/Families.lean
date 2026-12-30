module
public import TropicalRR.Phase07.LocalGlobal

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

theorem gluing :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    (∀ f ∈ H0 D, ∀ S : Star D, S.restrict f ∈ S.regular) ∧
    ∀ F : ∀ S : Star D, S.region → T, (∀ S, F S ∈ S.regular) →
      (∀ S U, ∀ (x : S.region) (y : U.region), x.val = y.val → F S x = F U y) →
      ∃! f, f ∈ H0 D ∧ ∀ S, S.restrict f = F S := by
  intro Y _ g E
  refine ⟨fun f h => restrictSection g f h,?_⟩
  intro F reg agree
  choose U eq interiorU using centralStar g E
  have atU (x : Y) : x ∈ (U x).region := interior_subset (interiorU x)
  let f : Y → T := fun x => F (U x) ⟨x,atU x⟩
  have all (S : Star E) : S.restrict f = F S :=
    funext fun x => agree (U x.val) S ⟨x.val,atU x.val⟩ x rfl
  refine ⟨f,⟨(globalFromLocal g E f).mpr ?_,all⟩,?_⟩
  · exact fun x => ⟨U x,eq x,mem_interior_iff_mem_nhds.mp (interiorU x),
      (all (U x)).symm ▸ reg (U x)⟩
  intro s h
  exact funext fun x => congrFun (h.2 (U x)) ⟨x,atU x⟩

end TropicalRR.After044
