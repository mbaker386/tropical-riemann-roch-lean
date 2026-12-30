module
public import TropicalRR.Phase05.UnitData
public import TropicalRR.Next.Systems
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo

def oneEdge (c : Chart X) (hi : InjOn c.run c.dom) (cov : c.closedArc = univ) : Cells X where
  verts := {c.src,c.dst}
  size := 1
  nonempty := zero_lt_one
  edge _ := c
  left_mem _ := by simp
  right_mem _ := by simp
  inj _ := hi
  off _ := by
    apply disjoint_left.mpr
    rintro x ⟨t,ht,rfl⟩ h
    rcases Finset.mem_insert.mp h with h|h
    · exact ht.1.ne' (hi (Ioo_subset_Icc_self ht) (zeroDom c) h)
    exact ht.2.ne (hi (Ioo_subset_Icc_self ht) (lenDom c) (Finset.mem_singleton.mp h))
  disjoint e f ne := (ne (Subsingleton.elim (α := Fin 1) e f)).elim
  cover x h := by
    obtain ⟨t,ht,rfl⟩ := show x ∈ c.closedArc by rw [cov]; trivial
    refine ⟨0,t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,rfl⟩
    · rintro rfl
      exact h (Finset.mem_insert_self _ _)
    intro eq
    exact h (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg c.run eq)))
  connected := by
    intro x hx y hy
    change x ∈ ({c.src,c.dst} : Finset X) at hx
    change y ∈ ({c.src,c.dst} : Finset X) at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact .refl
    · exact .single ⟨0,.inl ⟨rfl,rfl⟩⟩
    · exact .single ⟨0,.inr ⟨rfl,rfl⟩⟩
    exact .refl

variable [MetricSpace X] {c : Chart X}

theorem oneModel (hi : InjOn c.run c.dom) (cov : c.closedArc = univ)
    (d : ∀ s ∈ c.dom, ∀ t ∈ c.dom, dist (c.run s) (c.run t) = |s-t|) :
    ∃ M : Model X, M.toCells = oneEdge c hi cov := by
  let C := oneEdge c hi cov
  refine ⟨⟨C,(characterize (linked C)).mpr ?_⟩,rfl⟩
  intro f
  rw [lipIff,edgeIff]
  constructor
  · intro h _ a ha b hb
    exact (h _ _).trans_eq (d a ha b hb)
  intro h x y
  obtain ⟨s,hs,rfl⟩ := show x ∈ c.closedArc by rw [cov]; trivial
  obtain ⟨t,ht,rfl⟩ := show y ∈ c.closedArc by rw [cov]; trivial
  rw [d _ hs _ ht]
  exact h ⟨0,C.nonempty⟩ s hs t ht

theorem inverseCoord (hc : UnitInterval c) :
    ∃ z : X → ℝ, Continuous z ∧ (∀ x, z x ∈ c.dom ∧ c.run (z x) = x) ∧
      ∀ t ∈ c.dom, z (c.run t) = t := by
  have h (x : X) : x ∈ c.closedArc := by rw [hc.2.2]; trivial
  choose z hz ez using (show ∀ x, ∃ t ∈ c.dom, c.run t = x from h)
  have inv (t : ℝ) (ht : t ∈ c.dom) := hc.1.1 (hz (c.run t)) ht (ez _)
  refine ⟨z,continuous_iff_isClosed.mpr ?_,fun x => ⟨hz x,ez x⟩,inv⟩
  intro A hA
  have eq : z ⁻¹' A = c.run '' (c.dom ∩ A) := by
    ext x
    constructor
    · exact fun a => ⟨z x,⟨hz x,a⟩,ez x⟩
    rintro ⟨t,⟨b,a⟩,rfl⟩
    change z (c.run t) ∈ A
    rwa [inv t b]
  rw [eq]
  exact ((isCompact_Icc.inter_right hA).image_of_continuousOn (hc.1.2.1.mono inter_subset_left)).isClosed

end TropicalRR.After026
