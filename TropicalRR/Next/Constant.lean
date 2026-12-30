module
public import TropicalRR.Next.Group
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X]

theorem minOpen (f : RationalFunction X) (z : principal f = 0) :
    IsOpen {x | ∀ y, f.val x ≤ f.val y} := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨M,v,m,A⟩ := affineAt f x
  obtain ⟨r,p,H⟩ := rays M v
  have linear (i : M.EndAt x) : LinearEdge f.val (arm M i) (outOn M m x i) :=
    (linearOrient _ _ _ _).mpr (A _)
  have nonneg (i : M.EndAt x) : 0 ≤ outOn M m x i := by
    have h : f.val x ≤ f.val ((arm M i).run (arm M i).len) := hx _
    rw [linear i _ (lenDom _),show (arm M i).src = x from i.property] at h
    have w := nonneg_of_mul_nonneg_left (show 0 ≤ (outOn M m x i : ℝ) * (arm M i).len by linarith) (arm M i).pos
    exact_mod_cast w
  have k := divAt M m x
  rw [← principalEq f A,z,Finsupp.zero_apply] at k
  refine ⟨r,p,?_⟩
  intro y hy
  obtain ⟨i,t,ht,rfl⟩ := (H.2.1 y).mp hy
  have eq : outOn M m x i = 0 :=
    le_antisymm ((Finset.single_le_sum (s := Finset.univ) (f := outOn M m x)
        (fun j _ => nonneg j) (Finset.mem_univ i)).trans (by linarith)) (nonneg i)
  have same := linear i t ⟨ht.1,by linarith [ht.2,H.1 i]⟩
  rw [show (arm M i).src = x from i.property,eq,Int.cast_zero,zero_mul,add_zero] at same
  exact fun u => same.trans_le (hx u)

theorem constantIff (f : RationalFunction X) :
    principal f = 0 ↔ ∃ a, ∀ x, f.val x = a := by
  refine ⟨fun z => ?_,fun ⟨a,h⟩ => constantDiv f a h⟩
  obtain ⟨M,_,_⟩ := f.property
  let _ := compactModel M
  let _ := connectedModel M
  obtain ⟨a,_,h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (ratContinuous f).continuousOn
  let S := {x | ∀ y, f.val x ≤ f.val y}
  have C : IsClosed S := by
    rw [show S = ⋂ y, {x | f.val x ≤ f.val y} by ext; simp [S]]
    exact isClosed_iInter (fun y => isClosed_le (ratContinuous f) continuous_const)
  have hm : a ∈ S := fun y => h (mem_univ y)
  refine ⟨f.val a,fun x => le_antisymm ?_ (hm x)⟩
  by_contra n
  have pre := (connectedSpace_iff_univ.mp (connectedModel M)).isPreconnected
  obtain ⟨b,_,v,w⟩ := pre S Sᶜ (minOpen f z) C.isOpen_compl (by rw [union_compl_self])
    ⟨a,mem_univ _,hm⟩ ⟨x,mem_univ _,fun e => n (e a)⟩
  exact w v

end TropicalRR.Next
