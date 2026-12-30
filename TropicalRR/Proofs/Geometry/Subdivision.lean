module
public import TropicalRR.Proofs.Geometry.Pieces
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

theorem sumWidth {L : ℝ} (p : Partition L) : (∑ j, p.width j) = L := by
  have h := (Fin.sum_univ_succ p.x).symm.trans (Fin.sum_univ_castSucc p.x)
  rw [p.first,p.last,zero_add] at h
  simp only [Partition.width,Partition.hi,Partition.lo,Finset.sum_sub_distrib,h]
  exact add_sub_cancel_left _ _

theorem sumLength {A B : Atlas X} (P : Pieces A B) (e : A.Edge) :
    (∑ j, (B.edge (P.index ⟨e,j⟩)).len) = (A.edge e).len := by
  simp only [P.length_eq,sumWidth]

theorem pathReverse {A : Atlas X} {x y : X} (h : Relation.ReflTransGen A.Adj x y) :
    Relation.ReflTransGen A.Adj y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := step
    · exact (Relation.ReflTransGen.single ⟨e,.inr ⟨k,h⟩⟩).trans ih
    exact (Relation.ReflTransGen.single ⟨e,.inl ⟨k,h⟩⟩).trans ih

variable {A B : Atlas X}

/-- Reach each marked coordinate from the old initial vertex by the first pieces. -/
theorem markPath {c : Chart X} {p : Partition c.len}
    (adj : ∀ j, B.Adj (c.run (p.lo j)) (c.run (p.hi j))) (i : Fin (p.n+1)) :
    Relation.ReflTransGen B.Adj c.src (c.run (p.x i)) := by
  induction i using Fin.induction with
  | zero => rw [p.first]; exact .refl
  | succ j ih => exact .tail ih (adj j)

theorem finerConnected (con : A.Connected) (cov : ∀ x, x ∉ A.verts → ∃ e, x ∈ (A.edge e).openArc)
    (p : ∀ e, Partition (A.edge e).len)
    (adj : ∀ e j, B.Adj ((A.edge e).run ((p e).lo j)) ((A.edge e).run ((p e).hi j)))
    (gap : ∀ e j, ∀ t ∈ Ioo ((p e).lo j) ((p e).hi j), (A.edge e).run t ∉ B.verts) :
    B.Connected := by
  have along (e : A.Edge) : Relation.ReflTransGen B.Adj (A.edge e).src (A.edge e).dst := by
    have h := markPath (c := A.edge e) (p := p e) (adj e) (Fin.last (p e).n)
    rwa [(p e).last] at h
  have lift {x y} (h : Relation.ReflTransGen A.Adj x y) : Relation.ReflTransGen B.Adj x y := by
    induction h with
    | refl => exact .refl
    | tail _ edge ih =>
      obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge
      · exact ih.trans (along e)
      exact ih.trans (pathReverse (along e))
  have access (x : X) (hx : x ∈ B.verts) :
      ∃ a ∈ A.verts, Relation.ReflTransGen B.Adj a x := by
    by_cases v : x ∈ A.verts
    · exact ⟨x,v,.refl⟩
    obtain ⟨e,t,ht,rfl⟩ := cov x v
    obtain ⟨j,lo,hi⟩ := I01.findRight (p e) ⟨ht.1.le,ht.2⟩
    have eq : (p e).lo j = t := lo.eq_or_lt.resolve_right fun a => gap e j t ⟨a,hi⟩ hx
    refine ⟨_,A.left_mem e,?_⟩
    rw [← eq]
    exact markPath (c := A.edge e) (p := p e) (adj e) j.castSucc
  intro x hx y hy
  obtain ⟨a,ha,p₁⟩ := access x hx
  obtain ⟨b,hb,p₂⟩ := access y hy
  exact (pathReverse p₁).trans ((lift (con _ ha _ hb)).trans p₂)

def subchart (c : Chart X) (p : Partition c.len) (j : Fin p.n) : Chart X :=
  ⟨p.width j,sub_pos.mpr (I01.bounds p j).2.1,fun t => c.run (p.lo j + t)⟩

theorem subSrc (c : Chart X) (p : Partition c.len) (j : Fin p.n) :
    (subchart c p j).src = c.run (p.lo j) := by simp [Chart.src,subchart]

theorem subDst (c : Chart X) (p : Partition c.len) (j : Fin p.n) :
    (subchart c p j).dst = c.run (p.hi j) := by simp [Chart.dst,subchart,Partition.width]

theorem subOpen (c : Chart X) (p : Partition c.len) (j : Fin p.n) :
    (subchart c p j).openArc = c.run '' Ioo (p.lo j) (p.hi j) := by
  ext x
  constructor
  · rintro ⟨s,⟨hs,ht⟩,rfl⟩
    change s < p.hi j - p.lo j at ht
    exact ⟨_,⟨lt_add_of_pos_right _ hs,add_lt_of_lt_sub_left ht⟩,rfl⟩
  rintro ⟨s,⟨hs,ht⟩,rfl⟩
  exact ⟨s-p.lo j,⟨sub_pos.mpr hs,sub_lt_sub_right ht _⟩,by simp [subchart]⟩

theorem inner {L : ℝ} (p : Partition L) (j : Fin p.n) :
    Ioo (p.lo j) (p.hi j) ⊆ Ioo 0 L :=
  Ioo_subset_Ioo (I01.bounds p j).1 (I01.bounds p j).2.2

theorem samePiece {L : ℝ} {p : Partition L} {j k : Fin p.n} {t : ℝ}
    (hj : t ∈ Ioo (p.lo j) (p.hi j)) (hk : t ∈ Ioo (p.lo k) (p.hi k)) : j = k := by
  rcases lt_trichotomy j k with h|h|h
  · exact (hj.2.not_ge ((I01.ordered h).trans hk.1.le)).elim
  · exact h
  exact (hk.2.not_ge ((I01.ordered h).trans hj.1.le)).elim

end Geo
end TropicalRR
