module
public import TropicalRR.Proofs.Geometry.Recognize
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

variable [MetricSpace X] (M : Model X) {x : X}

def arm (i : M.EndAt x) := (M.edge i.val.1).orient i.val.2

theorem armLength (i : M.EndAt x) : (arm M i).len = (M.edge i.val.1).len :=
  orientLen _ _

theorem diffArm {i j : M.EndAt x} (h : i ≠ j) : i.val.1 ≠ j.val.1 := by
  rcases i with ⟨⟨e,b⟩,a⟩
  rcases j with ⟨⟨f,c⟩,d⟩
  change e ≠ f
  rintro rfl
  have q : ((M.edge e).orient b).src = ((M.edge e).orient c).src := a.trans d.symm
  cases b <;> cases c
  · exact h rfl
  · change (M.edge e).src = (M.edge e).flip.src at q
    exact endsNe M.toCells e (q.trans (flipSrc _))
  · change (M.edge e).flip.src = (M.edge e).src at q
    exact endsNe M.toCells e (q.symm.trans (flipSrc _))
  exact h rfl

theorem armClosed (i : M.EndAt x) {s : ℝ} (hs : s ∈ (M.edge i.val.1).dom) :
    (arm M i).run s ∈ (M.edge i.val.1).closedArc := by
  unfold arm
  cases i.val.2
  · exact ⟨s,hs,rfl⟩
  exact ⟨_,flipDom _ hs,rfl⟩

theorem armExact (i : M.EndAt x) {s t : ℝ}
    (hs : s ∈ (M.edge i.val.1).dom) (ht : t ∈ (M.edge i.val.1).dom)
    (small : |s-t| ≤ (M.edge i.val.1).len/2) :
    dist ((arm M i).run s) ((arm M i).run t) = |s-t| := by
  unfold arm
  cases i.val.2
  · exact halfExact M _ hs ht small
  have h := halfExact M _ (flipDom _ hs) (flipDom _ ht)
    (by rwa [sub_sub_sub_cancel_left,abs_sub_comm t s])
  rwa [sub_sub_sub_cancel_left,abs_sub_comm t s] at h

theorem armCenter (i : M.EndAt x) {s : ℝ} (a : 0 ≤ s) (b : s ≤ (M.edge i.val.1).len/2) :
    dist ((arm M i).run s) x = s := by
  have h : s ∈ (M.edge i.val.1).dom := ⟨a,by linarith⟩
  have d := armExact M i h (zeroDom _) (by simpa [abs_of_nonneg a] using b)
  have eq : (arm M i).run 0 = x := i.property
  rwa [eq,sub_zero,abs_of_nonneg a] at d

theorem facing (i : M.EndAt x) (p : X) (hp : p ∉ (M.edge i.val.1).openArc) {s : ℝ}
    (hs : s ∈ (M.edge i.val.1).dom) :
    dist p ((arm M i).run s) =
      min (dist p x + s) (dist p (arm M i).dst + (M.edge i.val.1).len - s) := by
  have base : (arm M i).src = x := i.property
  rw [← congrArg (dist p) base]
  unfold arm
  cases i.val.2
  · exact profile M _ p hp hs
  change dist p ((M.edge i.val.1).run ((M.edge i.val.1).len-s)) =
    min (dist p (M.edge i.val.1).flip.src+s)
      (dist p (M.edge i.val.1).flip.dst + (M.edge i.val.1).len-s)
  rw [profile M _ p hp (flipDom _ hs),flipSrc,flipDst,← add_sub_assoc,
    add_sub_assoc (dist p (M.edge i.val.1).dst),sub_sub_cancel,min_comm]

theorem vertexLower {r : ℝ} (hr : 0 < r) (short : ∀ e, r ≤ (M.edge e).len)
    {y : X} (vx : x ∈ M.verts) (vy : y ∈ M.verts) (ne : x ≠ y) : r ≤ dist x y := by
  classical
  let b (z : X) := if z = x then r else 0
  obtain ⟨h,l,v⟩ := vertexExt M.toCells b short (by intro z; unfold b; split <;> simp [hr.le])
  have k := lowerTest M l x y
  rw [v _ vx,v _ vy] at k
  simpa [b,Ne.symm ne] using k

end Geo
end TropicalRR
