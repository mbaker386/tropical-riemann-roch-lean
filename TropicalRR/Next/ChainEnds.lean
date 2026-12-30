module
public import TropicalRR.Next.ChainSlope
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

theorem sumAlong {n : ℕ} (x : X) (p : Fin (n+2) → X) (a : Fin (n+1) → ℤ) :
    (∑ j, endsAt x (p j.castSucc) (p j.succ) (a j) (a j)) =
      endsAt x (p 0) (p (Fin.last _)) (a 0) (a (Fin.last _)) +
      ∑ i : Fin n, atPoint x (p i.castSucc.succ) (1 - a i.castSucc + a i.succ) := by
  unfold endsAt
  rw [Finset.sum_add_distrib,Fin.sum_univ_succ (fun j => atPoint x (p j.castSucc) (a j)),
      Fin.sum_univ_castSucc (fun j => atPoint x (p j.succ) (1-a j))]
  have h (i : Fin n) :
      atPoint x (p i.castSucc.succ) (1 - a i.castSucc + a i.succ) =
      atPoint x (p i.castSucc.succ) (1 - a i.castSucc) + atPoint x (p i.succ.castSucc) (a i.succ) := by
    rw [show i.succ.castSucc = i.castSucc.succ from rfl]
    unfold atPoint
    split <;> simp
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  change atPoint x (p 0) (a 0) + _ + (_ + atPoint x (p (Fin.last _)) (1-a (Fin.last _))) = _
  abel

variable [MetricSpace X] {M N : Model X} (C : CutData M N) {t : N.Height}

def outerTerms (t : N.Height) (x : X) (e : M.Edge) :=
  endsAt x (M.edge e).src (M.edge e).dst (chainCeil C t e 0) (chainCeil C t e (Fin.last _))

def innerTerm (t : N.Height) (e : M.Edge) (i : Fin (innerCount C e)) :=
  1 - chainCeil C t e i.castSucc + chainCeil C t e i.succ

theorem groupTerms (g : Generic N t) (x : N.Vertex) :
    ceilingSum N t x = (∑ e, outerTerms C t x.val e) +
      ∑ z : InteriorIndex C, atPoint x.val (interiorNode C z).val (innerTerm C t z.1 z.2) := by
  rw [genericSum g,sumFine C,Fintype.sum_sigma,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [fineEdge C g]
  have h := sumAlong x.val (fun i => (node C e i).val) (chainCeil C t e)
  rw [nodeFirst,nodeLast] at h
  exact h

theorem sumOld (g : Generic N t) (x : M.Vertex) :
    ceilingSum N t (oldNode C x) = ∑ e, outerTerms C t x.val e := by
  rw [groupTerms C g]
  apply (add_eq_left.mpr ·)
  apply Finset.sum_eq_zero
  intro z _
  exact ite_eq_right (fun a => oldNeInterior C x z (Subtype.ext a.symm))

theorem sumJoint (g : Generic N t) (e : M.Edge) (i : Fin (innerCount C e)) :
    ceilingSum N t (cutNode C e i) = innerTerm C t e i := by
  rw [groupTerms C g]
  have z : (∑ j, outerTerms C t (cutNode C e i).val j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have n := jointOff C e i
    have l : (M.edge j).src ≠ (cutNode C e i).val := fun h => n (h ▸ M.left_mem j)
    have r : (M.edge j).dst ≠ (cutNode C e i).val := fun h => n (h ▸ M.right_mem j)
    simp [outerTerms,endsAt,atPoint,l,r]
  rw [z,zero_add,Finset.sum_eq_single_of_mem (⟨e,i⟩ : InteriorIndex C) (Finset.mem_univ _)]
  · exact ite_eq_left rfl
  intro y _ ne
  exact ite_eq_right (fun a => ne (interiorUnique C (Subtype.ext a)))

theorem defectOld (D : Divisor X) (g : Generic N t) (v : M.Vertex) :
    b N D t v.val = D v.val + 1 - ∑ e, outerTerms C t v.val e :=
  (defectAt D t (oldNode C v)).trans (by rw [sumOld C g]; rfl)

theorem defectJoint (D : Divisor X) (g : Generic N t) (e : M.Edge) (i : Fin (innerCount C e)) :
    b N D t (cutNode C e i).val = D (cutNode C e i).val +
      chainCeil C t e i.castSucc - chainCeil C t e i.succ := by
  rw [defectAt,sumJoint C g,innerTerm]
  omega

theorem supportOld {B : Divisor X} (s : Supports N B)
    (h : ∀ e i, B (cutNode C e i).val = 0) : Supports M B := by
  apply supportIff.mpr
  intro x v
  by_cases a : x ∈ N.verts
  · obtain ⟨j,q⟩ := codeSurj C (⟨x,a⟩ : N.Vertex)
    have w := congrArg (fun z : N.Vertex => z.val) q
    change (decodeNode C j).val = x at w
    rw [← w]
    cases j with
    | inl u => exact (v (w ▸ (show (decodeNode C (.inl u)).val ∈ M.verts from u.property))).elim
    | inr z => exact h z.1 z.2
  exact supportIff.mp s x a

end TropicalRR.Next
