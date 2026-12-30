module
public import TropicalRR.Phase06.LoopMetric
public import TropicalRR.Phase06.Chips
public import TropicalRR.Next.Interpolation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After036
open Set Next After026
open scoped Classical
universe u v w
variable {X : Type u}

open Geo
variable [MetricSpace X] {a l : Chart X}

theorem tailCeiling (g : IsMetricGraph X) (h : TailAndCircle a l) (s : l.interior)
    (f : X → ℝ) (x : X) (hx : x ∈ (tailModel g h s).verts) :
    let A := (f a.dst - f a.src) / a.len
    let B := (f (l.run s.val) - f a.dst) / s.val
    let C := (f a.dst - f (l.run s.val)) / (l.len-s.val)
    ceilingSum (tailModel g h s) (fun v => f v.val) ⟨x,hx⟩ =
      ((if a.src = x then ⌈A⌉ else 0) + (if a.dst = x then ⌈-A⌉ else 0)) +
      ((if a.dst = x then ⌈B⌉ else 0) + (if l.run s.val = x then ⌈-B⌉ else 0)) +
      ((if l.run s.val = x then ⌈C⌉ else 0) + (if a.dst = x then ⌈-C⌉ else 0)) := by
  intro A B C
  let M := tailModel g h s
  let r (e : Fin 3) :=
    ((f (M.edge e).dst - f (M.edge e).src) / (M.edge e).len)
  let w (e : Fin 3) : ℤ :=
    (if (M.edge e).src = x then ⌈r e⌉ else 0) + (if (M.edge e).dst = x then ⌈-r e⌉ else 0)
  have e : ceilingSum M (fun v => f v.val) ⟨x,hx⟩ = ∑ i : Fin 3, w i := by
    unfold ceilingSum
    apply Finset.sum_congr rfl
    intro i _
    simp only [Model.start,Model.finish,Subtype.mk.injEq]
    rfl
  have d : (M.edge (1 : Fin 3)).src = a.dst := h.2.2.1
  have b : (M.edge (2 : Fin 3)).src = l.run s.val := afterStart s
  have j : (M.edge (2 : Fin 3)).dst = a.dst := (afterFinish s).trans h.2.2.2.1
  rw [e,Fin.sum_univ_three]
  simp only [w,r,d,b,j]
  rfl

theorem tailInequalities (g : IsMetricGraph X) (h : TailAndCircle a l) (s : l.interior)
    {f : RationalFunction X} (m : FiniteSection (point a.src) f) :
    let A := (f.val a.dst - f.val a.src) / a.len
    let B := (f.val (l.run s.val) - f.val a.dst) / s.val
    let C := (f.val a.dst - f.val (l.run s.val)) / (l.len-s.val)
    ⌈A⌉ ≤ (1 : ℤ) ∧ ⌈-A⌉ + ⌈B⌉ + ⌈-C⌉ ≤ (0 : ℤ) ∧
      (point a.src + principal f) (l.run s.val) ≤ 0 - (⌈-B⌉ + ⌈C⌉) := by
  intro A B C
  let M := tailModel g h s
  have p : a.src ∈ M.verts := Finset.mem_insert_self _ _
  have q : a.dst ∈ M.verts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have t : l.run s.val ∈ M.verts :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have u : Supports M (point a.src) := by
    intro x hx
    have r : point a.src x ≠ 0 := Finsupp.mem_support_iff.mp hx
    by_cases k : a.src = x
    · exact k ▸ p
    simp [point,k] at r
  have k := (extension M _ u (fun v => f.val v.val)).2.2.2 f m (fun _ => rfl)
  have z (x) (hx : x ∈ M.verts) := k ⟨x,hx⟩
  have i := initialNe (tailShape h)
  have j : l.run s.val ≠ a.dst := circleOff (tailShape h) ⟨_,s.property,rfl⟩
  have b : a.src ≠ l.run s.val := fun e =>
    initialOff (tailShape h) ⟨_,Ioo_subset_Icc_self s.property,e.symm⟩
  have k₀ := (m _).trans (z _ p)
  have k₁ := (m _).trans (z _ q)
  have k₂ := z _ t
  simp only [M,tailCeiling,ite_false,ite_eq_left,i,i.symm,j,j.symm,b,b.symm,
    point,Finsupp.single_apply,add_zero,zero_add] at k₀ k₁ k₂
  exact ⟨sub_nonneg.mp k₀,sub_nonneg.mp k₁,k₂⟩

end TropicalRR.After036
