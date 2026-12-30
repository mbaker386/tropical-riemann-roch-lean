module
public import TropicalRR.Proofs.Geometry.CutCells

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

open Presentation
open scoped Classical
variable (P : Presentation)

theorem rawZero (e : Fin P.ne) :
    (P.atlas.edge e).run 0 = Point.vertex (P.tail e) := by
  simp [atlas,chart]

theorem rawLen (e : Fin P.ne) :
    (P.atlas.edge e).run (P.len e) = Point.vertex (P.head e) := by
  simp [atlas,chart,P.pos]

theorem rawInside (e : Fin P.ne) {s : ℝ} (hs : s ∈ Ioo 0 (P.len e)) :
    (P.atlas.edge e).run s = Point.inside e ⟨s,hs⟩ := by
  simp [atlas,chart,hs.1,hs.2]

theorem rawInj (e : P.atlas.Edge) :
    InjOn (P.atlas.edge e).run (P.atlas.edge e).interior := by
  intro s hs t ht h
  rw [rawInside P e hs,rawInside P e ht] at h
  exact congrArg (fun p : P.Point => match p with
    | .vertex _ => 0
    | .inside _ s => s.val) h

theorem rawDis (e f : P.atlas.Edge) (ne : e ≠ f) :
    Disjoint (P.atlas.edge e).openArc (P.atlas.edge f).openArc := by
  apply disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,h⟩
  rw [rawInside P e hs,rawInside P f ht] at h
  cases h
  exact ne rfl

theorem rawOff (e : P.atlas.Edge) :
    Disjoint (P.atlas.edge e).openArc (↑P.atlas.verts : Set P.Point) := by
  apply disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ h
  obtain ⟨i,_,q⟩ := Finset.mem_image.mp h
  rw [rawInside P e hs] at q
  cases q

theorem rawCover (x : P.Point) (hx : x ∉ P.atlas.verts) :
    ∃ e, x ∈ (P.atlas.edge e).openArc := by
  cases x with
  | vertex i => exact (hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
  | inside e s => exact ⟨e,s.val,s.property,rawInside P e s.property⟩

theorem rawConnected : P.atlas.Connected := by
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  refine Relation.ReflTransGen.lift (p := P.atlas.Adj) (Point.vertex (P := P)) ?_ i j (P.connected i j)
  rintro a b ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨e,.inl ⟨rawZero _ _,rawLen _ _⟩⟩
  exact ⟨e,.inr ⟨rawLen _ _,rawZero _ _⟩⟩

/-- Only the identification of the two ends of a loop can obstruct injectivity. -/
theorem rawPart (e : Fin P.ne) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ P.len e)
    (safe : P.tail e = P.head e → 0 < a ∨ b < P.len e) :
    InjOn (P.atlas.edge e).run (Icc a b) := by
  intro s hs t ht eq
  have ds : s ∈ (P.atlas.edge e).dom := ⟨ha.trans hs.1,hs.2.trans hb⟩
  have dt : t ∈ (P.atlas.edge e).dom := ⟨ha.trans ht.1,ht.2.trans hb⟩
  have impossible (q : P.tail e = P.head e) (z : a ≤ 0) (l : P.len e ≤ b) : False :=
    (safe q).elim (not_lt.mpr z) (not_lt.mpr l)
  rcases splitDom ds with rfl|rfl|i <;> rcases splitDom dt with rfl|rfl|j
  · rfl
  · rw [rawZero,show (P.atlas.edge e).len = P.len e from rfl,rawLen] at eq
    exact (impossible (Point.vertex.inj eq) hs.1 ht.2).elim
  · rw [rawZero,rawInside _ _ j] at eq; cases eq
  · rw [rawZero,show (P.atlas.edge e).len = P.len e from rfl,rawLen] at eq
    exact (impossible (Point.vertex.inj eq.symm) ht.1 hs.2).elim
  · rfl
  · rw [show (P.atlas.edge e).len = P.len e from rfl,rawLen,rawInside _ _ j] at eq; cases eq
  · rw [rawZero,rawInside _ _ i] at eq; cases eq
  · rw [show (P.atlas.edge e).len = P.len e from rfl,rawLen,rawInside _ _ i] at eq; cases eq
  exact rawInj P e i j eq

def rawCells (loopless : ∀ e, P.tail e ≠ P.head e) : Cells P.Point where
  toAtlas := P.atlas
  inj e := rawPart _ _ le_rfl le_rfl (fun h => (loopless e h).elim)
  off := rawOff P
  disjoint := rawDis P
  cover := rawCover P
  connected := rawConnected P

end Geo
end TropicalRR
