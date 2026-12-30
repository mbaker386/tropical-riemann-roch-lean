module
public import TropicalRR.Stars
public import TropicalRR.Next.Interior
public import TropicalRR.Next.Divisor
public import TropicalRR.Proofs.Geometry.Simple
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {M : Model X} {D : Divisor X} {x : X}

omit [MetricSpace X] in
theorem orientedInside (c : Chart X) (b : Bool) :
    (c.orient b).openArc ⊆ c.openArc := by
  cases b
  · exact fun _ h => h
  rintro _ ⟨t,ht,rfl⟩
  change 0 < t ∧ t < c.len at ht
  exact ⟨c.len-t,⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩,rfl⟩

omit [MetricSpace X] in
theorem orientedPair (c : Chart X) (b : Bool) :
    ({c.src,c.dst} : Set X) = {(c.orient b).src,(c.orient b).dst} := by
  cases b
  · rfl
  change _ = {c.flip.src,c.flip.dst}
  rw [flipSrc,flipDst]
  ext
  simp [or_comm]

theorem starMeet (s : M.Simple) {i j : M.EndAt x} (h : i ≠ j) :
    (arm M i).closedArc ∩ (arm M j).closedArc ⊆ {x} := by
  intro y hy
  have ne := diffArm M h
  by_cases v : y ∈ M.verts
  · by_contra hx
    have atTip (k : M.EndAt x) (mk : y ∈ (arm M k).closedArc) :
        ({(M.edge k.val.1).src,(M.edge k.val.1).dst} : Set X) = {x,y} := by
      have o : y ∉ (arm M k).openArc :=
        fun u => offArc M _ (orientedInside _ _ u) v
      have a : (arm M k).src = x := k.property
      have b := (diffEnds mk o).resolve_left (fun e => hx (e.trans a))
      rw [orientedPair _ k.val.2]
      change ({(arm M k).src,(arm M k).dst} : Set X) = _
      rw [a,← b]
    exact ne (s ((atTip i hy.1).trans (atTip j hy.2).symm))
  have inside (k : M.EndAt x) (mk : y ∈ (arm M k).closedArc) :
      y ∈ (M.edge k.val.1).openArc := by
    obtain ⟨t,ht,rfl⟩ := mk
    apply openAt M _ _ v
    apply armClosed M k
    rwa [Chart.dom,← armLength M k]
  exact False.elim (disjoint_left.mp (M.disjoint _ _ ne) (inside _ hy.1) (inside _ hy.2))

theorem starClear (d : Supports M D) (i : M.EndAt x) {y : X} (h : y ∈ (arm M i).openArc) :
    ¬Branch y ∧ D y = 0 := by
  have o := offArc M _ (orientedInside _ _ h)
  refine ⟨?_,supportIff.mp d y o⟩
  obtain ⟨N,_,q,_⟩ := simpleRefinement M {y}
  have v : y ∈ N.verts := q (Finset.mem_singleton_self _)
  rw [branchNumber v,← markValence M N y v,Model.valence,ite_eq_right o]
  decide

theorem exactStar (s : M.Simple) (d : Supports M D) (m : x ∈ M.verts) :
    ∃ S : Star D, S.center = x ∧ ∃ f : Fin S.n ≃ M.EndAt x,
      ∀ i, S.arm i = arm M (f i) := by
  let f := (Fintype.equivFin (M.EndAt x)).symm
  have p := Fintype.card_pos_iff.mpr (hasEnd m)
  have a : Directions x (fun i => arm M (f i)) := by
    refine ⟨fun i => ⟨armSegment _,(f i).property⟩,
      fun _ _ h => f.injective (germEnd m h),?_⟩
    intro c hc z
    obtain ⟨j,e⟩ := germFind m c hc z
    obtain ⟨i,rfl⟩ := f.surjective j
    exact ⟨i,e⟩
  exact ⟨⟨x,_,p,_,a,fun _ _ h => starMeet s (f.injective.ne h),
    fun i _ => starClear d (f i)⟩,rfl,f,fun _ => rfl⟩

theorem starFromModel :
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    (∀ M : Model X, M.Simple → Supports M D → ∀ x ∈ M.verts,
      ∃ S : Star D, S.center = x ∧ S.Realized M) := by
  intro X _ _ D M s d x m
  obtain ⟨S,rfl,f,h⟩ := exactStar s d m
  refine ⟨S,rfl,s,d,m,f,fun i => ?_⟩
  rw [h]
  exact ⟨rfl,fun _ _ => rfl⟩

end TropicalRR.After036
