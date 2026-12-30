module
public import TropicalRR.Local
public import TropicalRR.Phase05.Order
public import TropicalRR.Phase06.Sides
public import TropicalRR.Next.Crossing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo After026
variable [MetricSpace X] {D : Divisor X}

theorem centerIn (S : Star D) : S.center ∈ S.region := by
  let i : Fin S.n := ⟨0,S.pos⟩
  exact ⟨i,0,⟨le_rfl,(S.arm i).pos.le⟩,(S.directions.1 i).2⟩

theorem linearData (S : Star D) (f : X → ℝ) (m : Fin S.n → ℤ) (b : ℝ)
    (h : ∀ i, ∀ t ∈ (S.arm i).dom, f ((S.arm i).run t) = b + (m i : ℝ) * t) :
    S.localData f m := by
  intro i
  have at0 : f (S.arm i).src = b :=
    (h i 0 ⟨le_rfl,(S.arm i).pos.le⟩).trans (by simp)
  refine ⟨⟨_,(S.arm i).pos,le_rfl,fun t ht => by rw [at0]; exact h i t ht⟩,?_,?_⟩
  · apply I01.fromBreaks (S.arm i).pos ∅
    intro x y hx xy hy _
    refine ⟨m i,fun z hz => ?_⟩
    simp only [Function.comp_apply,h i z (Icc_subset_Icc hx hy hz),h i x ⟨hx,xy.le.trans hy⟩]
    ring
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy r s hr hs rs
  have hxy := convex_Icc (0 : ℝ) (S.arm i).len hx hy hr hs rs
  simp only [Function.comp_apply,h i x hx,h i y hy,h i _ hxy]
  simp only [smul_eq_mul]
  exact le_of_eq (by linear_combination b * rs)

theorem pasteArms (S : Star D) (m : Fin S.n → ℤ) (b : ℝ) :
    ∃ f : X → ℝ, f S.center = b ∧ S.localData f m ∧
      ∀ i, ∀ t ∈ (S.arm i).dom, f ((S.arm i).run t) = b + (m i : ℝ)*t := by
  let R (x : X) (a : ℝ) := ∀ i, ∀ t ∈ (S.arm i).dom, (S.arm i).run t = x →
    a = b + (m i : ℝ)*t
  have existsValue (x : X) : ∃ a, R x a := by
    by_cases hx : x ∈ S.region
    · obtain ⟨i,s,hs,es⟩ := hx
      refine ⟨b+(m i : ℝ)*s,?_⟩
      intro j t ht et
      by_cases e : i = j
      · subst j
        rw [(S.directions.1 i).1.1 hs ht (es.trans et.symm)]
      have xc : x = S.center := S.meet i j e ⟨⟨s,hs,es⟩,⟨t,ht,et⟩⟩
      have z (k) (v) (hv : v ∈ (S.arm k).dom) (ev : (S.arm k).run v = x) : v = 0 :=
        (S.directions.1 k).1.1 hv ⟨le_rfl,(S.arm k).pos.le⟩
          (ev.trans (xc.trans (S.directions.1 k).2.symm))
      simp [z i s hs es,z j t ht et]
    exact ⟨b,fun i t ht et => (hx ⟨i,t,ht,et⟩).elim⟩
  choose f hf using existsValue
  have l (i) (t) (ht : t ∈ (S.arm i).dom) := hf ((S.arm i).run t) i t ht rfl
  let i : Fin S.n := ⟨0,S.pos⟩
  exact ⟨f,(hf _ i 0 ⟨le_rfl,(S.arm i).pos.le⟩ (S.directions.1 i).2).trans (by simp),
    linearData S f m b l,l⟩

theorem zeroLocal (S : Star D) : S.localData (fun _ => 0) 0 :=
  linearData S _ _ 0 (by simp)

theorem initialUnique :
  ∀ {X : Type u} [MetricSpace X] {D : Divisor X} (S : Star D)
    (f g : X → ℝ) (a b : Fin S.n → ℤ), S.localData f a → S.localData g b →
    S.restrict (tropicalize f) = S.restrict (tropicalize g) → a = b := by
  intro Y _ E S f g m n p q eq
  funext i
  have agree (s : ℝ) (hs : s ∈ (S.arm i).dom) : f ((S.arm i).run s) = g ((S.arm i).run s) :=
    scalarInj (congrFun eq ⟨_,i,s,hs,rfl⟩)
  apply outUnique (p i).1
  obtain ⟨r,hr,le,h⟩ := (q i).1
  exact ⟨r,hr,le,fun s hs => by
    rw [agree s ⟨hs.1,hs.2.trans le⟩,h s hs,Chart.src,agree 0 ⟨le_rfl,(S.arm i).pos.le⟩]⟩

end TropicalRR.After044
