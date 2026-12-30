module
public import TropicalRR.Interval
import Mathlib.Tactic.Linarith

public section
namespace TropicalRR
open Set
universe u

namespace I01
variable {X : Type u} {c : Chart X}

theorem before_inj (hc : InjOn c.run c.dom) (z : c.interior) :
    InjOn (c.before z).run (c.before z).dom :=
  hc.mono (Icc_subset_Icc le_rfl z.property.2.le)

theorem after_mem (z : c.interior) {t : ℝ} (ht : t ∈ (c.after z).dom) :
    z.val + t ∈ c.dom :=
  ⟨add_nonneg z.property.1.le ht.1, by
    have h : t ≤ c.len - z.val := ht.2
    linarith⟩

theorem after_inj (hc : InjOn c.run c.dom) (z : c.interior) :
    InjOn (c.after z).run (c.after z).dom := by
  intro s hs t ht h
  exact add_left_cancel (hc (after_mem z hs) (after_mem z ht) h)

theorem flip_inj (hc : InjOn c.run c.dom) : InjOn c.flip.run c.flip.dom := by
  intro s hs t ht h
  have mem : ∀ x ∈ c.flip.dom, c.len - x ∈ c.dom :=
    fun x hx => ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have eq := hc (mem s hs) (mem t ht) h
  linarith

end I01

theorem chartRestriction :
  ∀ {X : Type u} (c : Chart X) (z : c.interior),
    (c.before z).dst = c.run z.val ∧ (c.after z).src = c.run z.val ∧
    (c.before z).src = c.src ∧ (c.after z).dst = c.dst ∧
    (c.before z).len + (c.after z).len = c.len ∧
    (∀ t ∈ (c.before z).dom, (c.before z).run t = c.run t) ∧
    (∀ t ∈ (c.after z).dom, (c.after z).run t = c.run (z.val + t)) ∧
    c.flip.flip.Agrees c ∧ (∀ t ∈ c.dom, c.flip.run (c.len - t) = c.run t) := by
  intro X c z
  simp [Chart.before, Chart.after, Chart.flip, Chart.dst, Chart.src, Chart.Agrees]

end TropicalRR
