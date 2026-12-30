module
public import TropicalRR.Phase05.Samples

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

theorem rangeSubtype (M : Submodule T (X → T)) : range M.subtype = (M : Set (X → T)) := by
  ext s
  exact ⟨by rintro ⟨x,rfl⟩; exact x.property,fun h => ⟨⟨s,h⟩,rfl⟩⟩

theorem translationEquivalence :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ (D : Divisor X)
    (h : RationalFunction X) (M N : Submodule T (X → T)),
    (↑M : Set (X → T)) = H0 D → (↑N : Set (X → T)) = H0 (D + principal h) →
    ∃ φ : M ≃ₗ[T] N, PreservesEvaluations M.subtype N.subtype φ ∧
      ∀ s : M, ∀ x, (φ s).val x = scalar (-h.val x) * s.val x := by
  intro X _ g D h M N a b
  have shiftMem (s : X → T) : s ∈ M ↔ (fun x => scalar (-h.val x) * s x) ∈ N := by
    change s ∈ (↑M : Set (X → T)) ↔ (fun x => scalar (-h.val x) * s x) ∈ (↑N : Set (X → T))
    rw [a,b]
    exact ((systems g).2 D).2.2 h s
  let f : M → N := fun s => ⟨_,(shiftMem _).mp s.property⟩
  let k : N → M := fun t => ⟨fun x => scalar (h.val x) * t.val x,(shiftMem _).mpr (by
    simp only [cancelScalar]
    exact t.property)⟩
  let φ : M ≃ₗ[T] N := {
    toFun := f
    invFun := k
    left_inv := fun s => Subtype.ext (funext fun x => by
      change scalar _ * (scalar _ * _) = _
      rw [← mul_assoc,scalarProd,add_neg_cancel,scalarZero,one_mul])
    right_inv := fun s => Subtype.ext (funext fun x => cancelScalar _ _)
    map_add' := fun s t => Subtype.ext (funext fun x => mul_add _ _ _)
    map_smul' := fun a s => Subtype.ext (funext fun x => mul_left_comm _ _ _) }
  exact ⟨φ,⟨fun x => -h.val x, fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem translateH0 :
  ∀ {X : Type u} [MetricSpace X] (_g : IsMetricGraph X) (D : Divisor X)
    (f : RationalFunction X),
    let D' := D + principal f
    h0 D = h0 D' := by
  intro X _ g D h
  obtain ⟨M,a,b⟩ := sectionModule g D
  obtain ⟨N,d,e⟩ := sectionModule g (D+principal h)
  obtain ⟨φ,w,_⟩ := translationEquivalence g D h M N a d
  have q := evaluationInvariant _ _ φ b e w
  rwa [rangeSubtype,rangeSubtype,a,d] at q

end TropicalRR.After026
