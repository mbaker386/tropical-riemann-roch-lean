module
public import TropicalRR.Proofs.Interval.Values

public section
namespace TropicalRR.I01
open Set TropicalRR.Interval
open scoped Classical
universe u
variable {X : Type u} {c : Chart X} {t : ℝ} {f : ℝ → ℝ} {D : Divisor X}

theorem endpointIndicator {a b : ℝ} (h : a < b) (m : ℤ) :
    (if b = t then m else 0) - (if a = t then m else 0) =
    (if t ∈ Ioc a b then m else 0) - (if t ∈ Ico a b then m else 0) := by
  simp only [mem_Ioc,mem_Ico]
  grind

theorem coefficient (hc : InjOn c.run c.dom) (hD : HasPieceDivisor c f D)
    (ht : t ∈ c.dom) : D (c.run t) = -leftVal c.len f t - rightVal c.len f t := by
  obtain ⟨p,m,h,rfl⟩ := hD
  rw [pieceDivisor,Finsupp.finsetSum_apply,← leftSum h ht,← rightSum h ht,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨l,lt,r⟩ := bounds p i
  have eq (s : ℝ) (hs : s ∈ c.dom) : c.run s = c.run t ↔ s = t :=
    ⟨hc hs ht,congrArg c.run⟩
  simp only [contribution,Finsupp.sub_apply,Finsupp.single_apply,
    eq (p.lo i) ⟨l,lt.le.trans r⟩,eq (p.hi i) ⟨l.trans lt.le,r⟩]
  exact endpointIndicator lt _

theorem outside (hD : HasPieceDivisor c f D) {x : X} (hx : x ∉ c.closedArc) : D x = 0 := by
  obtain ⟨p,m,_,rfl⟩ := hD
  rw [pieceDivisor,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨l,lt,r⟩ := bounds p i
  have ne (s : ℝ) (hs : s ∈ c.dom) : c.run s ≠ x := fun e => hx ⟨s,hs,e⟩
  simp [contribution,ne (p.lo i) ⟨l,lt.le.trans r⟩,ne (p.hi i) ⟨l.trans lt.le,r⟩]

theorem existsUniqueDivisor (hc : InjOn c.run c.dom) (pl : IntegralPL c.len f) :
    ∃! D, HasPieceDivisor c f D := by
  obtain ⟨p,m,h⟩ := pl
  have hd : HasPieceDivisor c f (pieceDivisor c p m) := ⟨p,m,h,rfl⟩
  refine ⟨_,hd,?_⟩
  intro E he
  ext x
  by_cases hx : x ∈ c.closedArc
  · obtain ⟨s,hs,rfl⟩ := hx
    rw [coefficient hc he hs,coefficient hc hd hs]
  · rw [outside he hx,outside hd hx]

end TropicalRR.I01
