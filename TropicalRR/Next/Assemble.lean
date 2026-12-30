module
public import TropicalRR.Next.Affine

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

open TropicalRR.Interval
variable [MetricSpace X]

theorem marksBound {L : ℝ} (p : Partition L) (i : Fin (p.n+1)) :
    p.x i ∈ Icc 0 L :=
  ⟨p.first.symm.trans_le (p.strict.monotone (Fin.zero_le i)),
    (p.strict.monotone (Fin.le_last i)).trans_eq p.last⟩

theorem realizeCuts (M : Model X) (p : ∀ e, Partition (M.edge e).len) :
    ∃ N : Model X, ∃ C : CutData M N, C.cuts = p := by
  let I := Σ e : M.Edge, Fin ((p e).n+1)
  let z (i : I) := (M.edge i.1).run ((p i.1).x i.2)
  let V := M.verts ∪ Finset.univ.image z
  have mark (e i) : (M.edge e).run ((p e).x i) ∈ V :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨e,i⟩,Finset.mem_univ _,rfl⟩)
  have gap : ∀ e j, ∀ t ∈ Ioo ((p e).lo j) ((p e).hi j), (M.edge e).run t ∉ V := by
    intro e j t ht v
    have h := inner (p e) j ht
    rcases Finset.mem_union.mp v with m|a
    · exact notVertex M.toCells e h m
    obtain ⟨⟨f,i⟩,_,q⟩ := Finset.mem_image.mp a
    change (M.edge f).run ((p f).x i) = _ at q
    have k : (M.edge e).run t ∈ (M.edge f).openArc :=
      openAt M f ⟨_,marksBound (p f) i,q⟩ (notVertex M.toCells e h)
    have eq := uniqueEdge (C := M.toCells) (e := e) (f := f) ⟨_,h,rfl⟩ k
    subst f
    have E := M.inj e (marksBound (p e) i) (Ioo_subset_Icc_self h) q
    have left : j.castSucc < i := (p e).strict.lt_iff_lt.mp (ht.1.trans_eq E.symm)
    have right : i < j.succ := (p e).strict.lt_iff_lt.mp (E.trans_lt ht.2)
    change j.val < i.val at left
    change i.val < j.val + 1 at right
    omega
  obtain ⟨B,_,C,h,_⟩ := splitCells M.toAtlas V p Finset.subset_union_left M.connected M.cover
    M.disjoint (fun e => (M.inj e).mono Ioo_subset_Icc_self) mark gap
    (fun e j => (M.inj e).mono (Icc_subset_Icc (I01.bounds (p e) j).1 (I01.bounds (p e) j).2.2))
  exact ⟨⟨B,(pieceMetric C (linked M.toCells) (linked B)).mp M.pathMetric⟩,C,h⟩

theorem assemble (M : Model X) {f : X → ℝ}
    (pl : ∀ e, IntegralPL (M.edge e).len (f ∘ (M.edge e).run)) : IsRational f := by
  choose p k A using pl
  obtain ⟨N,C,q⟩ := realizeCuts M p
  subst p
  obtain ⟨m,H,_⟩ := induceAffine C k A
  exact ⟨N,m,H⟩

theorem ratContinuous (f : RationalFunction X) : Continuous f.val := by
  obtain ⟨M,m,h⟩ := f.property
  exact affineContinuous h

theorem rationalOnAnyModel :
  ∀ {X : Type u} [MetricSpace X] (M : Model X) (f : X → ℝ),
    IsRational f ↔ Continuous f ∧
      ∀ e, Interval.IntegralPL (M.edge e).len (f ∘ (M.edge e).run) := by
  intro X _ M f
  exact ⟨fun h => ⟨ratContinuous ⟨f,h⟩,onEdge M ⟨f,h⟩⟩,fun h => assemble M h.2⟩

end TropicalRR.Next
