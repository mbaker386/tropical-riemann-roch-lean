module
public import TropicalRR.Proofs.Interval.Transport
public import TropicalRR.Proofs.Interval.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace TropicalRR.I01
open Set TropicalRR.Interval
universe u
variable {X : Type u} {c : Chart X} {f : ℝ → ℝ} {t : ℝ} {D A B : Divisor X}

theorem beforeSubset (c : Chart X) (z : c.interior) :
    (c.before z).closedArc ⊆ c.closedArc :=
  Set.image_mono (Icc_subset_Icc le_rfl z.property.2.le)

theorem afterSubset (c : Chart X) (z : c.interior) :
    (c.after z).closedArc ⊆ c.closedArc := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨_,after_mem z hs,rfl⟩

theorem beforeAt (hc : InjOn c.run c.dom) (z : c.interior)
    (hD : HasPieceDivisor c f D) (hA : HasPieceDivisor (c.before z) f A)
    (ht : t ∈ c.dom) :
    A (c.run t) = if t < z.val then D (c.run t)
      else if t = z.val then -leftVal c.len f t else 0 := by
  by_cases h : t ≤ z.val
  · have ht' : t ∈ (c.before z).dom := ⟨ht.1,h⟩
    have pl : IntegralPL z.val f := by
      obtain ⟨p,m,h,_⟩ := hA
      exact ⟨p,m,h⟩
    have e := coefficient (before_inj hc z) hA ht'
    change A (c.run t) = -leftVal z.val f t - rightVal z.val f t at e
    obtain ⟨l,r⟩ := beforeVals z.property.2 pl ht'
    rw [e,l]
    rcases h.eq_or_lt with eq|lt
    · subst t
      simp [rightEnd]
    · rw [ite_eq_left lt,r lt,coefficient hc hD ht]
  · have no : c.run t ∉ (c.before z).closedArc := by
      rintro ⟨s,hs,hs'⟩
      have he : s = t := hc ⟨hs.1,hs.2.trans z.property.2.le⟩ ht hs'
      exact h (he ▸ (show s ≤ z.val from hs.2))
    rw [outside hA no,ite_eq_right (fun lt => h lt.le),ite_eq_right (fun eq => h eq.le)]

theorem afterAt (hc : InjOn c.run c.dom) (z : c.interior)
    (hD : HasPieceDivisor c f D)
    (hB : HasPieceDivisor (c.after z) (fun s => f (z.val+s)) B)
    (ht : t ∈ c.dom) :
    B (c.run t) = if t < z.val then 0
      else if t = z.val then -rightVal c.len f t else D (c.run t) := by
  by_cases h : t < z.val
  · have no : c.run t ∉ (c.after z).closedArc := by
      rintro ⟨s,hs,hs'⟩
      have he : z.val + s = t := hc (after_mem z hs) ht hs'
      exact h.not_ge (he ▸ le_add_of_nonneg_right hs.1)
    rw [outside hB no,ite_eq_left h]
  rw [ite_eq_right h]
  have hz := le_of_not_gt h
  have ht' : t-z.val ∈ (c.after z).dom :=
    ⟨sub_nonneg.mpr hz,show t-z.val ≤ c.len-z.val by linarith [ht.2]⟩
  have pl : IntegralPL (c.len-z.val) (fun s => f (z.val+s)) := by
    obtain ⟨p,m,k,_⟩ := hB
    exact ⟨p,m,k⟩
  have e := coefficient (after_inj hc z) hB ht'
  simp only [Chart.after, add_sub_cancel] at e
  obtain ⟨r,l⟩ := afterVals z.property.1 pl (show t ∈ Icc z.val c.len from ⟨hz,ht.2⟩)
  rw [e,r]
  rcases hz.eq_or_lt with eq|lt
  · subst t
    simp [leftZero]
  · rw [ite_eq_right lt.ne',l lt,coefficient hc hD ht]

theorem glue (hc : InjOn c.run c.dom) (z : c.interior) (hD : HasPieceDivisor c f D)
    (hA : HasPieceDivisor (c.before z) f A)
    (hB : HasPieceDivisor (c.after z) (fun s => f (z.val+s)) B) :
    D = A + B := by
  ext x
  rw [Finsupp.add_apply]
  by_cases hx : x ∈ c.closedArc
  · obtain ⟨t,ht,rfl⟩ := hx
    rw [beforeAt hc z hD hA ht, afterAt hc z hD hB ht]
    by_cases lt : t < z.val
    · simp [lt]
    by_cases eq : t = z.val
    · rw [ite_eq_right lt,ite_eq_right lt,ite_eq_left eq,ite_eq_left eq,coefficient hc hD ht]
      ring
    · simp [lt,eq]
  · rw [outside hD hx,outside hA (fun h => hx (beforeSubset c z h)),
      outside hB (fun h => hx (afterSubset c z h)),add_zero]

end TropicalRR.I01
