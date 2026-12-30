module
public import TropicalRR.Next.Alternative
public import TropicalRR.Sections

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable {I : Type v} [Fintype I]

theorem requestValue (p : I ↪ X) (m : I → ℕ) (i : I) : requests p m (p i) = (m i : ℤ) := by
  rw [requests,Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ h
  exact Finsupp.single_eq_of_ne (fun e => h (p.injective e.symm))

theorem inRequests (p : I ↪ X) (m : I → ℕ) {x : X} (a : 0 < requests p m x) :
    ∃ j, p j = x := by
  by_contra n
  apply a.ne'
  rw [requests,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun j _ => Finsupp.single_eq_of_ne (fun h => n ⟨j,h.symm⟩))

variable [MetricSpace X] {M : Model X} {D E : Divisor X}

theorem testHeight (d : Supports M D) (e : Supports M E) (h : Test D E) :
    ∃ t, Generic M t ∧ b M D t ≤ E := by
  obtain ⟨t,k,w⟩ := (empty_iff_exists_generic_nonpositive M (D-E) (supportSub d e)).mp h.2
  rw [subtractDefect d e,sub_nonpos] at w
  exact ⟨t,k,w⟩

theorem selection :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X →
  ∀ (D : Divisor X) {I : Type v} [Fintype I] [Nonempty I] (p : I ↪ X) (m : I → ℕ),
    (∀ i, 0 < m i) → Test D (requests p m) →
    ∃ t : I → ℝ, ∀ f : RationalFunction X, FiniteSection D f →
      ∀ i, (∀ j, f.val (p i) - t i ≤ f.val (p j) - t j) →
        (D + principal f) (p i) < (m i : ℤ) := by
  intro X _ g D I _ _ p m pos test
  obtain ⟨M,_,_,_,d,e,_⟩ := supportingRefinement (Classical.choice g) D (requests p m) 0
  obtain ⟨t,_,k⟩ := testHeight d e test
  have marked (i : I) : p i ∈ M.verts := by
    apply e
    apply Finsupp.mem_support_iff.mpr
    rw [requestValue]
    exact_mod_cast (pos i).ne'
  let v := fun i => (⟨p i,marked i⟩ : M.Vertex)
  refine ⟨fun i => t (v i),?_⟩
  intro f s i h
  obtain ⟨x,w⟩ := finiteMin (M := M) (fun j => f.val j.val - t j)
  have a := (minBound d t s (v := x) w).trans_le (k x.val)
  obtain ⟨j,r⟩ := inRequests p m (x := x.val) (lt_of_le_of_lt (s x.val) a)
  have same : v j = x := Subtype.ext r
  have z (y : M.Vertex) : f.val (v i).val - t (v i) ≤ f.val y.val - t y := by
    have u : f.val (v i).val - t (v i) ≤ f.val (v j).val - t (v j) := h j
    rw [same] at u
    exact u.trans (w y)
  exact (minBound d t s (v := v i) z).trans_le ((k _).trans_eq (requestValue p m i))

end TropicalRR.Next
