module
public import TropicalRR.Next.Crossing

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable {f g : X → ℝ} {c : Chart X} {l r : ℤ}

theorem slopeLe (h : ∀ x, f x ≤ g x) (e : f c.src = g c.src)
    (a : HasOutgoing f c l) (b : HasOutgoing g c r) : l ≤ r := by
  obtain ⟨s,p,_,u⟩ := a
  obtain ⟨t,q,_,v⟩ := b
  have k := h (c.run (min s t))
  have pos := lt_min p q
  rw [u _ ⟨pos.le,min_le_left _ _⟩,v _ ⟨pos.le,min_le_right _ _⟩,e] at k
  exact_mod_cast le_of_mul_le_mul_right (le_of_add_le_add_left k) pos

theorem minSlope (e : f c.src = g c.src)
    (a : HasOutgoing f c l) (b : HasOutgoing g c r) :
    HasOutgoing (fun x => min (f x) (g x)) c (min l r) := by
  obtain ⟨s,p,sl,u⟩ := a
  obtain ⟨t,q,_,v⟩ := b
  refine ⟨_,lt_min p q,(min_le_left _ _).trans sl,fun x hx => ?_⟩
  dsimp only
  rw [u _ ⟨hx.1,hx.2.trans (min_le_left _ _)⟩,v _ ⟨hx.1,hx.2.trans (min_le_right _ _)⟩,e,
    min_self,Int.cast_min,min_mul_of_nonneg _ _ hx.1,min_add_add_left]

variable [MetricSpace X]

theorem touching (f g : RationalFunction X) (h : ∀ x, f.val x ≤ g.val x)
    (x : X) (e : f.val x = g.val x) : principal g x ≤ principal f x := by
  obtain ⟨M,v,_⟩ := affineAt f x
  obtain ⟨c,H⟩ := allEnds v
  obtain ⟨m,a,b⟩ := principalDirs f x H
  obtain ⟨n,u,w⟩ := principalDirs g x H
  rw [b,w,neg_le_neg_iff]
  exact Finset.sum_le_sum (fun i _ => slopeLe h (by rw [(H.1 i).2,e]) (a i) (u i))

theorem rationalCalculus :
  ∀ {X : Type u} [MetricSpace X] (f g : RationalFunction X),
    (∃ h : RationalFunction X, h.val = f.val + g.val ∧
      principal h = principal f + principal g) ∧
    (∃ h : RationalFunction X, h.val = -f.val ∧ principal h = -principal f) ∧
    (principal f = 0 ↔ ∃ a, ∀ x, f.val x = a) ∧
    (∃ h : RationalFunction X, h.val = (fun x => min (f.val x) (g.val x)) ∧
      (∀ x, f.val x ≤ g.val x → principal f x ≤ principal h x) ∧
      (∀ x, g.val x ≤ f.val x → principal g x ≤ principal h x) ∧
      ∀ c, Segment c → f.val c.src = g.val c.src → ∀ l r,
        HasOutgoing f.val c l → HasOutgoing g.val c r → HasOutgoing h.val c (min l r)) := by
  intro X _ f g
  let h : RationalFunction X := ⟨_,rationalMin f g⟩
  refine ⟨rationalAdd f g,rationalNeg f,constantIff f,h,rfl,?_,?_,?_⟩
  · exact fun x e => touching h f (fun _ => min_le_left _ _) x (min_eq_left e)
  · exact fun x e => touching h g (fun _ => min_le_right _ _) x (min_eq_right e)
  exact fun _ _ e _ _ => minSlope e

end TropicalRR.Next
