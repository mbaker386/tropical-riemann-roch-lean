module
public import TropicalRR.Next.Interpolation
public import TropicalRR.Next.Rank

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {M : Model X} {D E : Divisor X}

theorem liftValue (a : M.Vertex → ℤ) (x : M.Vertex) : liftVertices M a x.val = a x := by
  rw [liftVertices,Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp
  intro y _ ne
  exact Finsupp.single_eq_of_ne (fun h => ne (Subtype.ext h.symm))

theorem liftSupport (a : M.Vertex → ℤ) : Supports M (liftVertices M a) := by
  apply supportIff.mpr
  intro x hx
  rw [liftVertices,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro y _
  exact Finsupp.single_eq_of_ne (fun h => hx (h.symm ▸ y.property))

theorem defectAt (D : Divisor X) (t : M.Height) (x : M.Vertex) :
    b M D t x.val = D x.val + 1 - ceilingSum M t x :=
  liftValue (fun y => D y.val + 1 - ceilingSum M t y) x

theorem defectOff (D : Divisor X) (t : M.Height) {x : X} (h : x ∉ M.verts) :
    b M D t x = 0 := supportIff.mp (liftSupport _) x h

theorem onVerts (h : Supports M D) (k : Supports M E)
    (w : ∀ x : M.Vertex, D x.val = E x.val) : D = E := by
  ext x
  by_cases v : x ∈ M.verts
  · exact w ⟨x,v⟩
  rw [supportIff.mp h x v,supportIff.mp k x v]

theorem vertexSum (h : Supports M D) : degree D = ∑ x : M.Vertex, D x.val := by
  have w := onVerts h (liftSupport (fun x : M.Vertex => D x.val)) (fun x => (liftValue (fun y : M.Vertex => D y.val) x).symm)
  exact (congrArg degree w).trans (by simp only [liftVertices,degree,map_sum,Finsupp.degree_single])

theorem supportSub (h : Supports M D) (k : Supports M E) : Supports M (D-E) :=
  supportIff.mpr fun x hx => by rw [Finsupp.sub_apply,supportIff.mp h x hx,
    supportIff.mp k x hx,sub_zero]

theorem supportPos (h : Supports M D) : Supports M (positivePart D) :=
  supportIff.mpr fun x hx => by rw [pp,supportIff.mp h x hx,max_self]

theorem supportNeg (h : Supports M D) : Supports M (negativePart D) :=
  supportIff.mpr fun x hx => by rw [np,supportIff.mp h x hx,neg_zero,max_self]

theorem defectIncrement :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (D B : Divisor X), Supports M D →
    Supports M B → ∀ t : M.Height, b M (D + B) t = b M D t + B := by
  intro X _ M D B _ k t
  ext x
  by_cases v : x ∈ M.verts
  · let i : M.Vertex := ⟨x,v⟩
    change b M (D+B) t i.val = (b M D t + B) i.val
    rw [Finsupp.add_apply,defectAt,defectAt,Finsupp.add_apply]
    omega
  rw [defectOff _ _ v,Finsupp.add_apply,defectOff _ _ v,supportIff.mp k x v,add_zero]

theorem subtractDefect (h : Supports M D) (k : Supports M E) (t : M.Height) :
    b M (D-E) t = b M D t - E := by
  have q := defectIncrement M (D-E) E (supportSub h k) k t
  rw [sub_add_cancel] at q
  rw [q,add_sub_cancel_right]

theorem defectThreshold :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (D : Divisor X), Supports M D →
    ∀ t, ((∃ f : RationalFunction X, FiniteSection D f ∧ ExtendsHeight M t f.val) ↔
      ∀ v : M.Vertex, 0 < b M D t v.val) ∧
    IsLeast {E : Divisor X | Effective E ∧ Supports M E ∧ b M (D - E) t ≤ 0}
      (positivePart (b M D t)) := by
  intro X _ M D h t
  refine ⟨(extension M D h t).1.trans ?_,?_,?_⟩
  · apply forall_congr'
    intro x
    rw [defectAt]
    omega
  · have s : Supports M (positivePart (b M D t)) := supportPos (liftSupport _)
    refine ⟨le_sup_right,s,?_⟩
    rw [subtractDefect h s,sub_nonpos]
    exact le_sup_left
  rintro E ⟨a,k,w⟩
  rw [subtractDefect h k,sub_nonpos] at w
  exact sup_le w a

end TropicalRR.Next
