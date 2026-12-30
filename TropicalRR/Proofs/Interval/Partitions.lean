module
public import TropicalRR.Proofs.Interval.Germs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace TropicalRR.I01
open Set TropicalRR.Interval
open scoped Classical
variable {L : ℝ} {f : ℝ → ℝ}

/-- Sort the prescribed breakpoints in the interval together with its two ends.
Inserting an existing vertex leaves the set unchanged. -/
theorem sortedPartition (hL : 0 < L) (S : Finset ℝ) :
    ∃ p : Partition L, ∀ i, ∀ t ∈ S, t ∉ Ioo (p.lo i) (p.hi i) := by
  let T := insert 0 (insert L (S.filter (· ∈ Icc 0 L)))
  have h0 : (0 : ℝ) ∈ T := by simp [T]
  have h1 : L ∈ T := by simp [T]
  have ht : ∀ t ∈ T, t ∈ Icc 0 L := by
    intro t h
    simp only [T, Finset.mem_insert, Finset.mem_filter] at h
    rcases h with rfl|rfl|h
    · exact ⟨le_rfl,hL.le⟩
    · exact ⟨hL.le,le_rfl⟩
    · exact h.2
  have hc := Finset.one_lt_card.mpr ⟨0,h0,L,h1,hL.ne⟩
  let n := T.card - 1
  have hh : T.card = n+1 := by dsimp [n]; omega
  let e := T.orderEmbOfFin hh
  have he : ∀ t ∈ T, ∃ j, e j = t := by
    intro t h
    change t ∈ Set.range (T.orderEmbOfFin hh)
    rwa [Finset.range_orderEmbOfFin]
  have end0 : e 0 = 0 := by
    obtain ⟨j,hj⟩ := he _ h0
    exact le_antisymm ((e.monotone (Fin.zero_le j)).trans_eq hj)
      (ht _ (T.orderEmbOfFin_mem hh 0)).1
  have end1 : e (Fin.last n) = L := by
    obtain ⟨j,hj⟩ := he _ h1
    exact le_antisymm (ht _ (T.orderEmbOfFin_mem hh _)).2
      (hj.symm.trans_le (e.monotone (Fin.le_last j)))
  let p : Partition L := ⟨n,by dsimp [n]; omega,e,end0,end1,e.strictMono⟩
  refine ⟨p,?_⟩
  intro i t h hgap
  obtain ⟨hlo,_,hhi⟩ := bounds p i
  have ti : t ∈ Icc 0 L := ⟨hlo.trans hgap.1.le, hgap.2.le.trans hhi⟩
  obtain ⟨j,hj⟩ := he t (by simp [T,h,ti.1,ti.2])
  have hlt : e i.castSucc < e j := hgap.1.trans_eq hj.symm
  have hgt : e j < e i.succ := hj.trans_lt hgap.2
  have h1 : i.val < j.val := e.lt_iff_lt.mp hlt
  have h2 : j.val < i.val+1 := e.lt_iff_lt.mp hgt
  omega

theorem fromBreaks (hL : 0 < L) (S : Finset ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ L → (∀ t ∈ S, t ∉ Ioo a b) →
      ∃ k : ℤ, ∀ y ∈ Icc a b, f y = f a + (k : ℝ)*(y-a)) :
    IntegralPL L f := by
  obtain ⟨p,gap⟩ := sortedPartition hL S
  have pieces := fun (i : Fin p.n) =>
    h _ _ (bounds p i).1 (bounds p i).2.1 (bounds p i).2.2 (gap i)
  exact ⟨p,fun i => (pieces i).choose,fun i => (pieces i).choose_spec⟩

theorem between {p : Partition L} {m : Fin p.n → ℤ} (h : AffinePieces p m f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ L)
    (gap : ∀ j, p.x j ∉ Ioo a b) :
    ∃ k : ℤ, ∀ y ∈ Icc a b, f y = f a + (k : ℝ)*(y-a) := by
  obtain ⟨i,h₁,h₂⟩ := findRight p (show a ∈ Ico 0 L from ⟨ha,hab.trans_le hb⟩)
  have H : b ≤ p.hi i := le_of_not_gt (fun e => gap i.succ ⟨h₂,e⟩)
  refine ⟨m i,?_⟩
  rintro y ⟨h₃,h₄⟩
  rw [h i y ⟨h₁.trans h₃,h₄.trans H⟩,h i a ⟨h₁,h₂.le⟩]
  ring

theorem trim (h : IntegralPL L f) {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d)
    (he : s + d ≤ L) : IntegralPL d (fun y => f (s+y)) := by
  obtain ⟨p,m,h⟩ := h
  apply fromBreaks hd (Finset.univ.image fun i => p.x i - s)
  intro a b ha hab hb gap
  obtain ⟨k,H⟩ := between h (a := s+a) (b := s+b) (by linarith)
    (by linarith) (by linarith) (by
      intro j hj
      exact gap (p.x j - s) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
        ⟨by linarith [hj.1], by linarith [hj.2]⟩)
  refine ⟨k,?_⟩
  rintro y ⟨h₁,h₂⟩
  rw [H (s+y) ⟨by linarith,by linarith⟩]
  ring

theorem reversePL (hL : 0 < L) (h : IntegralPL L f) :
    IntegralPL L (fun y => f (L-y)) := by
  obtain ⟨p,m,h⟩ := h
  apply fromBreaks hL (Finset.univ.image fun i => L - p.x i)
  intro a b ha hab hb gap
  obtain ⟨k,H⟩ := between h (a := L-b) (b := L-a) (by linarith)
    (by linarith) (by linarith) (by
      intro j hj
      exact gap (L - p.x j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
        ⟨by linarith [hj.2], by linarith [hj.1]⟩)
  refine ⟨-k,?_⟩
  rintro y ⟨h₁,h₂⟩
  rw [H (L-y) ⟨by linarith,by linarith⟩, H (L-a) ⟨by linarith,le_rfl⟩,Int.cast_neg]
  ring

end TropicalRR.I01
