module
public import TropicalRR.Next.ChainNodes

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] {M N : Model X} (C : CutData M N)

abbrev InteriorIndex := Σ e : M.Edge, Fin (innerCount C e)

def interiorNode (z : InteriorIndex C) := cutNode C z.1 z.2

theorem nodeUnique (e : M.Edge) : Function.Injective (node C e) := by
  intro i j eq
  exact (posStrict C e).injective (M.inj e (posDom C e i) (posDom C e j) (congrArg Subtype.val eq))

theorem interiorUnique : Function.Injective (interiorNode C) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ q
  change cutNode C e i = cutNode C f j at q
  have a := jointOpen C e i
  rw [q] at a
  have h : e = f := uniqueEdge a (jointOpen C f j)
  subst f
  have u := nodeUnique C e (show node C e i.castSucc.succ = node C e j.castSucc.succ from q)
  have eq : i = j := Fin.ext (Nat.succ.inj (congrArg Fin.val u))
  rw [eq]

theorem jointOff (e : M.Edge) (i : Fin (innerCount C e)) :
    (cutNode C e i).val ∉ M.verts := offArc M e (jointOpen C e i)

theorem oldNeInterior (v : M.Vertex) (z : InteriorIndex C) :
    oldNode C v ≠ interiorNode C z := by
  intro h
  have a : (oldNode C v).val ∈ M.verts := v.property
  rw [h] at a
  exact jointOff C z.1 z.2 a

def decodeNode := Sum.elim (oldNode C) (interiorNode C)

theorem codeUnique : Function.Injective (decodeNode C) := by
  rintro (v|i) (w|j) h
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : N.Vertex => x.val) h))
  · exact (oldNeInterior C v j h).elim
  · exact (oldNeInterior C w i h.symm).elim
  exact congrArg Sum.inr (interiorUnique C h)

theorem codeExists (e : M.Edge) (i : Fin (innerCount C e + 2)) :
    ∃ j, decodeNode C j = node C e i := by
  cases i using Fin.cases with
  | zero => exact ⟨.inl _,(nodeFirst C e).symm⟩
  | succ k =>
    cases k using Fin.lastCases with
    | last => exact ⟨.inl _,(nodeLast C e).symm⟩
    | cast i => exact ⟨.inr ⟨e,i⟩,rfl⟩

theorem codeSurj : Function.Surjective (decodeNode C) := by
  intro v
  obtain ⟨k,h⟩ := incident N.connected v.property
  obtain ⟨e,j,rfl⟩ := eachFine C k
  have a := codeExists C e j.castSucc
  have b := codeExists C e j.succ
  rcases h with l|r
  · have w : N.start (indexOf C e j) = v := Subtype.ext l
    rw [← w]
    rcases fineEnds C e j with ⟨_,s,_⟩|⟨_,s,_⟩
    · rwa [s]
    rwa [s]
  have w : N.finish (indexOf C e j) = v := Subtype.ext r
  rw [← w]
  rcases fineEnds C e j with ⟨_,_,s⟩|⟨_,_,s⟩
  · rwa [s]
  rwa [s]

def nodeEquiv : M.Vertex ⊕ InteriorIndex C ≃ N.Vertex :=
  Equiv.ofBijective (decodeNode C) ⟨codeUnique C,codeSurj C⟩

theorem sumNodes {A : Type v} [AddCommMonoid A] (f : N.Vertex → A) :
    (∑ x, f x) = (∑ v, f (oldNode C v)) + ∑ e, ∑ i, f (cutNode C e i) := by
  rw [← Equiv.sum_comp (nodeEquiv C) f,Fintype.sum_sum_type,Fintype.sum_sigma]
  rfl

theorem assembleNodes (x : M.Height) (g : ∀ e : M.Edge, Fin (innerCount C e+2) → ℝ)
    (l : ∀ e, g e 0 = x (M.start e)) (r : ∀ e, g e (Fin.last _) = x (M.finish e)) :
    ∃ y : N.Height, restrictHeight (M := M) (N := N) C.keeps y = x ∧ ∀ e i, y (node C e i) = g e i := by
  let F : M.Vertex ⊕ InteriorIndex C → ℝ :=
    Sum.elim x (fun z => g z.1 z.2.castSucc.succ)
  let y := F ∘ (nodeEquiv C).symm
  have w (j) : y (decodeNode C j) = F j := congrArg F ((nodeEquiv C).symm_apply_apply j)
  have o (v) : y (oldNode C v) = x v := w (.inl v)
  refine ⟨y,funext o,?_⟩
  intro e i
  cases i using Fin.cases with
  | zero => rw [nodeFirst,o,l]
  | succ k =>
    cases k using Fin.lastCases with
    | last => exact (congrArg y (nodeLast C e)).trans ((o _).trans (r e).symm)
    | cast j => exact w (.inr ⟨e,j⟩)

end TropicalRR.Next
