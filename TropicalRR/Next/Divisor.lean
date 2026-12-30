module
public import TropicalRR.Divisors
public import TropicalRR.Proofs.Geometry.Cut

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

theorem pp (D : Divisor X) (x : X) : positivePart D x = max (D x) 0 := rfl
theorem np (D : Divisor X) (x : X) : negativePart D x = max (-D x) 0 := rfl

theorem divisorLaws :
  ∀ {X : Type u} (D : Divisor X),
    D = (∑ x ∈ D.support, D x • point x) ∧
    degree D = (∑ x ∈ D.support, D x) ∧
    D = positivePart D - negativePart D ∧
    Disjoint (supp (positivePart D)) (supp (negativePart D)) ∧
    (∀ x, positivePart D x = max (D x) 0 ∧ negativePart D x = max (-D x) 0) := by
  intro X D
  refine ⟨?_,rfl,?_,?_,fun x => ⟨pp D x,np D x⟩⟩
  · simpa only [point,Finsupp.smul_single,smul_eq_mul,mul_one] using
      (show D = ∑ x ∈ D.support, Finsupp.single x (D x) from D.sum_single.symm)
  · ext x
    rw [Finsupp.sub_apply,pp,np]
    omega
  rw [Set.disjoint_left]
  intro x a b
  have l := Finsupp.mem_support_iff.mp a
  have r := Finsupp.mem_support_iff.mp b
  rw [pp] at l
  rw [np] at r
  omega

variable [MetricSpace X] {M : Model X} {D : Divisor X}

theorem supportIff : Supports M D ↔ ∀ x ∉ M.verts, D x = 0 := by
  constructor
  · exact fun h x hx => by_contra fun n => hx (h (Finsupp.mem_support_iff.mpr n))
  intro h x hx
  exact by_contra fun n => Finsupp.mem_support_iff.mp hx (h x n)

theorem supportingRefinement :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (D E F : Divisor X),
    ∃ N : Model X, N.verts = M.verts ∪ D.support ∪ E.support ∪ F.support ∧
      Refines N M ∧ Nonempty (CutData M N) ∧ Supports N D ∧ Supports N E ∧ Supports N F := by
  intro X _ M D E F
  obtain ⟨N,e,C,_⟩ := cut M (D.support ∪ E.support ∪ F.support)
  rw [← Finset.union_assoc,← Finset.union_assoc] at e
  refine ⟨N,e,C.keeps,⟨C⟩,?_,?_,?_⟩ <;> intro x h <;>
    rw [Finset.mem_coe,e] <;> simp only [Finset.mem_union]
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  exact .inr h

end TropicalRR.Next
