module
public import TropicalRR.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace TropicalRR.I01
open Set TropicalRR.Interval
variable {L x : ℝ} {f : ℝ → ℝ} {p : Partition L} {m : Fin p.n → ℤ}

theorem bounds (p : Partition L) (i : Fin p.n) :
    0 ≤ p.lo i ∧ p.lo i < p.hi i ∧ p.hi i ≤ L := by
  refine ⟨?_, p.strict Fin.castSucc_lt_succ, ?_⟩
  · exact p.first ▸ p.strict.monotone (Fin.zero_le i.castSucc)
  · have h := p.strict.monotone (Fin.le_last i.succ)
    rwa [p.last] at h

theorem ordered {i j : Fin p.n} (h : i < j) : p.hi i ≤ p.lo j :=
  p.strict.monotone (show i.succ ≤ j.castSucc from h)

theorem cross (p : Partition L) (P : ℝ → Prop) (a : P 0) (b : ¬P L) :
    ∃ i, P (p.lo i) ∧ ¬P (p.hi i) := by
  by_contra hn
  have all : ∀ j, P (p.x j) := by
    intro j
    induction j using Fin.induction with
    | zero => rwa [p.first]
    | succ i ih => exact of_not_not (fun no => hn ⟨i, ih, no⟩)
  exact b (p.last ▸ all (Fin.last p.n))

theorem findRight (p : Partition L) (hx : x ∈ Ico 0 L) :
    ∃ i, x ∈ Ico (p.lo i) (p.hi i) := by
  obtain ⟨i,a,b⟩ := cross p (· ≤ x) hx.1 (not_le.mpr hx.2)
  exact ⟨i,a,lt_of_not_ge b⟩

theorem findLeft (p : Partition L) (hx : x ∈ Ioc 0 L) :
    ∃ i, x ∈ Ioc (p.lo i) (p.hi i) := by
  obtain ⟨i,a,b⟩ := cross p (· < x) hx.1 (not_lt.mpr hx.2)
  exact ⟨i,a,le_of_not_gt b⟩

theorem affineRight {a b : ℝ} {k : ℤ} (ha : 0 ≤ a) (hb : b ≤ L)
    (eq : ∀ t ∈ Icc a b, f t = f a + (k : ℝ)*(t-a))
    (hx : x ∈ Ico a b) : rightOut L f x k := by
  obtain ⟨h,g⟩ := hx
  refine ⟨b-x,sub_pos.mpr g,ha.trans h,by linarith,?_⟩
  rintro t ⟨h₁,h₂⟩
  rw [eq (x+t) ⟨by linarith,by linarith⟩,eq x ⟨h,g.le⟩]
  ring

theorem affineLeft {a b : ℝ} {k : ℤ} (ha : 0 ≤ a) (hb : b ≤ L)
    (eq : ∀ t ∈ Icc a b, f t = f a + (k : ℝ)*(t-a))
    (hx : x ∈ Ioc a b) : leftOut L f x (-k) := by
  obtain ⟨h,g⟩ := hx
  refine ⟨x-a,sub_pos.mpr h,g.trans hb,sub_le_self _ ha,?_⟩
  rintro t ⟨h₁,h₂⟩
  rw [eq (x-t) ⟨by linarith,by linarith⟩,eq x ⟨h.le,g⟩, Int.cast_neg]
  ring

theorem pieceRight (a : AffinePieces p m f) {i : Fin p.n}
    (h : x ∈ Ico (p.lo i) (p.hi i)) : rightOut L f x (m i) :=
  affineRight (bounds p i).1 (bounds p i).2.2 (a i) h

theorem pieceLeft (a : AffinePieces p m f) {i : Fin p.n}
    (h : x ∈ Ioc (p.lo i) (p.hi i)) : leftOut L f x (-(m i)) :=
  affineLeft (bounds p i).1 (bounds p i).2.2 (a i) h

theorem hasRight (a : IntegralPL L f) (hx : x ∈ Ico 0 L) : ∃ k, rightOut L f x k := by
  obtain ⟨p,m,h⟩ := a
  obtain ⟨i,e⟩ := findRight p hx
  exact ⟨_,pieceRight h e⟩

theorem hasLeft (a : IntegralPL L f) (hx : x ∈ Ioc 0 L) : ∃ k, leftOut L f x k := by
  obtain ⟨p,m,h⟩ := a
  obtain ⟨i,e⟩ := findLeft p hx
  exact ⟨_,pieceLeft h e⟩

theorem germUnique {g : ℝ → ℝ} {a r s : ℝ} {m n : ℤ} (hr : 0 < r) (hs : 0 < s)
    (u : ∀ t ∈ Icc 0 r, g t = a + (m : ℝ)*t)
    (v : ∀ t ∈ Icc 0 s, g t = a + (n : ℝ)*t) : m = n := by
  have ht := lt_min hr hs
  have he := (u _ ⟨ht.le, min_le_left r s⟩).symm.trans (v _ ⟨ht.le,min_le_right r s⟩)
  exact Int.cast_injective (α := ℝ) (mul_right_cancel₀ ht.ne' (add_left_cancel he))

theorem uniqueRight {k n : ℤ} (u : rightOut L f x k) (v : rightOut L f x n) : k = n := by
  obtain ⟨_,hr,_,_,hu⟩ := u
  obtain ⟨_,hs,_,_,hv⟩ := v
  exact germUnique (g := fun t => f (x+t)) hr hs hu hv

theorem uniqueLeft {k n : ℤ} (u : leftOut L f x k) (v : leftOut L f x n) : k = n := by
  obtain ⟨_,hr,_,_,hu⟩ := u
  obtain ⟨_,hs,_,_,hv⟩ := v
  exact germUnique (g := fun t => f (x-t)) hr hs hu hv

end TropicalRR.I01
