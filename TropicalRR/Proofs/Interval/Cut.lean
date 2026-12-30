module
public import TropicalRR.Proofs.Interval.Pieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace TropicalRR
open Set TropicalRR.Interval
universe u

namespace I01
variable {X : Type u} {c : Chart X} {f : ℝ → ℝ} {D E : Divisor X}

theorem reversedDivisor (hc : InjOn c.run c.dom) (pl : IntegralPL c.len f)
    (hD : HasPieceDivisor c f D)
    (hE : HasPieceDivisor c.flip (fun s => f (c.len-s)) E) : E = D := by
  ext x
  by_cases hx : x ∈ c.closedArc
  · obtain ⟨t,ht,rfl⟩ := hx
    have ht' : c.len-t ∈ c.flip.dom := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have e := coefficient (flip_inj hc) hE ht'
    simp only [Chart.flip,sub_sub_cancel] at e
    obtain ⟨l,r⟩ := flipVals pl ht
    rw [e,l,r,coefficient hc hD ht]
    ring
  · have no : x ∉ c.flip.closedArc := by
      rintro ⟨s,hs,rfl⟩
      exact hx ⟨c.len-s,⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩,rfl⟩
    rw [outside hE no,outside hD hx]

theorem reversal (hc : InjOn c.run c.dom) (pl : IntegralPL c.len f)
    (hD : HasPieceDivisor c f D) (E : Divisor X) :
    HasPieceDivisor c.flip (fun s => f (c.len-s)) E ↔ E = D := by
  refine ⟨reversedDivisor hc pl hD, ?_⟩
  intro e
  obtain ⟨F,hF⟩ := (existsUniqueDivisor (flip_inj hc) (reversePL c.pos pl)).exists
  rw [e, ← reversedDivisor hc pl hD hF]
  exact hF

end I01
open I01

theorem oneCut :
  ∀ {X : Type u} (c : Chart X), InjOn c.run c.dom →
    ∀ (f : ℝ → ℝ), IntegralPL c.len f → ∀ z : c.interior,
    let h := fun t => f (z.val + t)
    (∃! D, HasPieceDivisor c f D) ∧
    (∃! A, HasPieceDivisor (c.before z) f A) ∧
    (∃! B, HasPieceDivisor (c.after z) h B) ∧
    ∀ D A B, HasPieceDivisor c f D → HasPieceDivisor (c.before z) f A →
      HasPieceDivisor (c.after z) h B →
        D = A + B ∧
        (∃ l r : ℤ, leftOut c.len f z.val l ∧ rightOut c.len f z.val r ∧
          A (c.run z.val) = -l ∧ B (c.run z.val) = -r ∧
          D (c.run z.val) = -l - r) ∧
        (∀ E, HasPieceDivisor c.flip (fun s => f (c.len - s)) E ↔ E = D) := by
  intro X c hc f pl z
  have hz := z.property
  have pl₁ : IntegralPL (c.before z).len f := by
    have h := trim pl (s := 0) le_rfl hz.1 (by simpa only [zero_add] using hz.2.le)
    change IntegralPL z.val f
    simpa only [zero_add] using h
  have pl₂ : IntegralPL (c.after z).len (fun t => f (z.val+t)) :=
    trim pl (d := c.len - z.val) hz.1.le (sub_pos.mpr hz.2) (by rw [add_sub_cancel])
  refine ⟨existsUniqueDivisor hc pl,existsUniqueDivisor (before_inj hc z) pl₁,
    existsUniqueDivisor (after_inj hc z) pl₂,?_⟩
  intro D A B hD hA hB
  refine ⟨glue hc z hD hA hB,?_,reversal hc pl hD⟩
  have ht : z.val ∈ c.dom := ⟨hz.1.le,hz.2.le⟩
  refine ⟨_,_,leftAt pl ⟨hz.1,hz.2.le⟩,rightAt pl ⟨hz.1.le,hz.2⟩,
    ?_,?_,coefficient hc hD ht⟩
  · simpa using beforeAt hc z hD hA ht
  · simpa using afterAt hc z hD hB ht

end TropicalRR
