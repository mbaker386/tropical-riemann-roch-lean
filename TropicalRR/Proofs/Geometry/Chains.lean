module
public import TropicalRR.Geometry.Comparison
import Mathlib.Tactic.Linarith

public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable {A : Atlas X} {x y z : X} {a b : ℝ}

theorem zeroDom (c : Chart X) : (0 : ℝ) ∈ c.dom := ⟨le_rfl,c.pos.le⟩
theorem lenDom (c : Chart X) : c.len ∈ c.dom := ⟨c.pos.le,le_rfl⟩
theorem midInt (c : Chart X) : c.len/2 ∈ c.interior :=
  ⟨half_pos c.pos,half_lt_self c.pos⟩

theorem chainNonneg (p : A.Chain x y a) : 0 ≤ a := by
  induction p with
  | nil => exact le_rfl
  | step _ _ _ _ ih => exact add_nonneg ih (abs_nonneg _)

theorem move (e : A.Edge) {s t : ℝ} (hs : s ∈ (A.edge e).dom) (ht : t ∈ (A.edge e).dom) :
    A.Chain ((A.edge e).run s) ((A.edge e).run t) |t-s| := by
  simpa only [zero_add] using Atlas.Chain.step e hs ht (Atlas.Chain.nil _)

theorem appendChain (p : A.Chain x y a) (q : A.Chain y z b) : A.Chain x z (a+b) := by
  induction q with
  | nil => simpa
  | step e hs ht _ ih => rw [← add_assoc]; exact .step e hs ht ih

theorem reverseChain (p : A.Chain x y a) : A.Chain y x a := by
  induction p with
  | nil => exact .nil _
  | step e hs ht _ ih =>
    rw [add_comm,abs_sub_comm]
    exact appendChain (move e ht hs) ih

theorem pathChain (p : Relation.ReflTransGen A.Adj x y) : (A.costs x y).Nonempty := by
  induction p with
  | refl => exact ⟨0,Atlas.Chain.nil _⟩
  | tail _ edge ih =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edge
    · exact ⟨_,Atlas.Chain.step e (zeroDom _) (lenDom _) hl⟩
    · exact ⟨_,Atlas.Chain.step e (lenDom _) (zeroDom _) hl⟩

theorem incident (con : A.Connected) (hx : x ∈ A.verts) :
    ∃ e : A.Edge, (A.edge e).src = x ∨ (A.edge e).dst = x := by
  let i : A.Edge := ⟨0,A.nonempty⟩
  cases con _ (A.left_mem i) _ hx with
  | refl => exact ⟨i,.inl rfl⟩
  | tail _ h =>
    obtain ⟨e,⟨_,h⟩|⟨_,h⟩⟩ := h
    · exact ⟨e,.inr h⟩
    · exact ⟨e,.inl h⟩

theorem allArcs (con : A.Connected) (cov : ∀ x, x ∉ A.verts → ∃ e, x ∈ (A.edge e).openArc)
    (x : X) : ∃ e, x ∈ (A.edge e).closedArc := by
  by_cases hx : x ∈ A.verts
  · obtain ⟨e,h|h⟩ := incident con hx
    · exact ⟨e,0,zeroDom _,h⟩
    · exact ⟨e,_,lenDom _,h⟩
  obtain ⟨e,s,hs,rfl⟩ := cov x hx
  exact ⟨e,s,Ioo_subset_Icc_self hs,rfl⟩

@[expose]
def Linked (A : Atlas X) := ∀ x y, (A.costs x y).Nonempty

theorem linkedOf (con : A.Connected) (cov : ∀ x, x ∉ A.verts → ∃ e, x ∈ (A.edge e).openArc) :
    Linked A := by
  intro x y
  obtain ⟨e,s,hs,rfl⟩ := allArcs con cov x
  obtain ⟨f,t,ht,rfl⟩ := allArcs con cov y
  obtain ⟨l,p⟩ := pathChain (con _ (A.left_mem e) _ (A.left_mem f))
  exact ⟨_,Atlas.Chain.step f (zeroDom _) ht (appendChain (move e hs (zeroDom _)) p)⟩

theorem linked (C : Cells X) : Linked C.toAtlas := linkedOf C.connected C.cover

theorem glb (h : Linked A) (x y : X) : IsGLB (A.costs x y) (A.chainDist x y) :=
  isGLB_csInf (h x y) ⟨0,fun _ p => chainNonneg p⟩

theorem dcNonneg (h : Linked A) (x y : X) : 0 ≤ A.chainDist x y :=
  (glb h x y).2 (show 0 ∈ lowerBounds _ from fun _ p => chainNonneg p)

theorem dcSelf (h : Linked A) (x : X) : A.chainDist x x = 0 :=
  le_antisymm ((glb h x x).1 (show 0 ∈ A.costs x x from .nil _)) (dcNonneg h x x)

theorem dcComm (h : Linked A) (x y : X) : A.chainDist x y = A.chainDist y x :=
  le_antisymm ((glb h y x).2 fun _ p => (glb h x y).1 (reverseChain p))
    ((glb h x y).2 fun _ p => (glb h y x).1 (reverseChain p))

theorem dcTri (h : Linked A) (x y z : X) :
    A.chainDist x z ≤ A.chainDist x y + A.chainDist y z := by
  apply sub_le_iff_le_add.mp
  apply (glb h x y).2
  intro a p
  change A.chainDist x z - A.chainDist y z ≤ a
  rw [sub_le_comm]
  apply (glb h y z).2
  intro b q
  exact sub_le_iff_le_add'.mpr ((glb h x z).1 (appendChain p q))

theorem edgeIff {h : X → ℝ} : A.EdgeLip h ↔
    ∀ e s, s ∈ (A.edge e).dom → ∀ t ∈ (A.edge e).dom,
    |h ((A.edge e).run s) - h ((A.edge e).run t)| ≤ |s-t| := by
  simp [Atlas.EdgeLip,lipschitzOnWith_iff_dist_le_mul,Real.dist_eq]

theorem chainBound {f : X → ℝ} (h : A.EdgeLip f) (p : A.Chain x y a) :
    |f x - f y| ≤ a := by
  induction p with
  | nil => simp
  | step e hs ht _ ih =>
    rw [abs_sub_comm] at ih
    rw [abs_sub_comm, add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add (edgeIff.mp h e _ ht _ hs) ih)

theorem dcLip (h : Linked A) (f : X → ℝ) : A.EdgeLip f ↔
    ∀ x y, |f x - f y| ≤ A.chainDist x y := by
  constructor
  · exact fun hf x y => (glb h x y).2 fun _ p => chainBound hf p
  · intro hf
    apply edgeIff.mpr
    intro e s hs t ht
    rw [abs_sub_comm s t]
    exact (hf _ _).trans ((glb h _ _).1 (move e hs ht))

end Geo
end TropicalRR
