module
public import TropicalRR.Proofs.Geometry.Refine

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable [MetricSpace X] {M N : Model X}

theorem partEnds (P : CutData M N) (r : ∀ e j, P.rev e j = false) (e : M.Edge)
    (j : Fin (P.cuts e).n) :
    let c := N.edge (P.index ⟨e,j⟩)
    c.src = (M.edge e).run ((P.cuts e).lo j) ∧
      c.dst = (M.edge e).run ((P.cuts e).hi j) := by
  have a := P.eq_on e j
  rw [r] at a
  have b := (I01.bounds (P.cuts e) j).2.1
  have w : 0 ≤ (P.cuts e).width j := sub_nonneg.mpr b.le
  constructor
  · simpa only [add_zero] using! a 0 ⟨le_rfl,w⟩
  dsimp only [Chart.dst]
  rw [P.length_eq]
  simpa only [Partition.width,add_sub_cancel] using! a _ ⟨w,le_rfl⟩

theorem internalTip (P : CutData M N) (r : ∀ e j, P.rev e j = false)
    (mid : ∀ e, (M.edge e).run ((M.edge e).len/2) ∈ N.verts)
    (e : M.Edge) (j : Fin (P.cuts e).n) :
    ∃ x ∈ ({(M.edge e).run ((P.cuts e).lo j),(M.edge e).run ((P.cuts e).hi j)} : Set X),
      x ∈ (M.edge e).openArc := by
  obtain ⟨lo,lt,hi⟩ := I01.bounds (P.cuts e) j
  rcases lo.eq_or_lt with a|a
  · rcases hi.eq_or_lt with b|b
    · have w : (P.cuts e).width j = (M.edge e).len := by rw [Partition.width,← a,b,sub_zero]
      have m := midInt (M.edge e)
      have eq := P.eq_on e j _ (show (M.edge e).len/2 ∈ Icc 0 ((P.cuts e).width j) by
        rw [w]; exact Ioo_subset_Icc_self m)
      rw [r,← a,zero_add] at eq
      have ni : (M.edge e).len/2 ∈ (N.edge (P.index ⟨e,j⟩)).interior := by
        rw [Chart.interior,P.length_eq,w]; exact m
      exact (offArc N _ ⟨_,ni,eq⟩ (mid e)).elim
    exact ⟨_,by exact .inr rfl,_,⟨lo.trans_lt lt,b⟩,rfl⟩
  exact ⟨_,by exact .inl rfl,_,⟨a,lt.trans_le hi⟩,rfl⟩

theorem tipsClosed (M : Model X) (e : M.Edge) (p : Partition (M.edge e).len) (j : Fin p.n) :
    ({(M.edge e).run (p.lo j),(M.edge e).run (p.hi j)} : Set X) ⊆ (M.edge e).closedArc := by
  obtain ⟨a,b,c⟩ := I01.bounds p j
  rintro x (rfl|h)
  · exact ⟨_,⟨a,b.le.trans c⟩,rfl⟩
  exact ⟨_,⟨a.trans b.le,c⟩,show _ = x from (mem_singleton_iff.mp h).symm⟩

theorem tipsOrdered (M : Model X) (e : M.Edge) (p : Partition (M.edge e).len) {j k : Fin p.n}
    (h : j < k) : (M.edge e).run (p.lo j) ∉
      ({(M.edge e).run (p.lo k),(M.edge e).run (p.hi k)} : Set X) := by
  obtain ⟨a,b,c⟩ := I01.bounds p j
  obtain ⟨d,f,g⟩ := I01.bounds p k
  have lt := b.trans_le (I01.ordered (p := p) h)
  have u := M.inj e (show p.lo j ∈ (M.edge e).dom from ⟨a,b.le.trans c⟩)
  simp only [mem_insert_iff,mem_singleton_iff]
  rintro (q|q)
  · exact lt.ne (u ⟨d,f.le.trans g⟩ q)
  exact (lt.trans f).ne (u ⟨d.trans f.le,g⟩ q)

theorem privateSimple (P : CutData M N) (r : ∀ e j, P.rev e j = false)
    (mid : ∀ e, (M.edge e).run ((M.edge e).len/2) ∈ N.verts) : N.Simple := by
  intro i k eq
  obtain ⟨⟨e,j⟩,rfl⟩ := P.index.surjective i
  obtain ⟨⟨f,l⟩,rfl⟩ := P.index.surjective k
  dsimp only at eq
  rw [(partEnds P r e j).1,(partEnds P r e j).2,(partEnds P r f l).1,
    (partEnds P r f l).2] at eq
  obtain ⟨x,hx,h⟩ := internalTip P r mid e j
  rw [eq] at hx
  have ef := uniqueEdge (C := M.toCells) (e := e) (f := f) h
    (openAt M f (tipsClosed M f _ l hx) (offArc M e h))
  subst f
  rcases lt_trichotomy j l with a|a|a
  · exact (tipsOrdered M e (P.cuts e) a (by rw [← eq]; simp)).elim
  · rw [a]
  exact (tipsOrdered M e (P.cuts e) a (by rw [eq]; simp)).elim

end Geo
open Geo

theorem simpleRefinement :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (S : Finset X),
    ∃ N : Model X, N.Simple ∧ S ⊆ N.verts ∧ Nonempty (CutData M N) := by
  classical
  intro X _ M S
  let T := Finset.univ.image fun e : M.Edge => (M.edge e).run ((M.edge e).len/2)
  obtain ⟨N,h,P,r,_⟩ := cut M (S ∪ T)
  have mid : ∀ e, (M.edge e).run ((M.edge e).len/2) ∈ N.verts := by
    intro e
    rw [h]
    exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩))
  refine ⟨N,privateSimple P r mid,?_,⟨P⟩⟩
  rw [h]
  exact fun _ hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx)

end TropicalRR
