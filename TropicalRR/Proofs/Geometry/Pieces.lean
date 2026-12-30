module
public import TropicalRR.Proofs.Geometry.Metric
public import TropicalRR.Proofs.Interval.Germs
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR
open Set
universe u v
namespace Geo
variable {X : Type u}

def Short (c : Chart X) (h : X → ℝ) := ∀ s ∈ c.dom, ∀ t ∈ c.dom,
    |h (c.run s) - h (c.run t)| ≤ |s-t|

theorem orientLen (c : Chart X) (r : Bool) : (c.orient r).len = c.len := by
  cases r <;> rfl

theorem flipDom (c : Chart X) {s : ℝ} (hs : s ∈ c.dom) : c.len - s ∈ c.dom :=
  ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

theorem shortOrient (c : Chart X) (h : X → ℝ) (r : Bool) :
    Short (c.orient r) h ↔ Short c h := by
  cases r
  · exact Iff.rfl
  change Short c.flip h ↔ Short c h
  constructor
  · intro k s hs t ht
    have a := k _ (flipDom c hs) _ (flipDom c ht)
    simpa only [Chart.flip,sub_sub_cancel,sub_sub_sub_cancel_left,abs_sub_comm t s] using a
  intro k s hs t ht
  have a := k _ (flipDom c hs) _ (flipDom c ht)
  rwa [sub_sub_sub_cancel_left,abs_sub_comm t s] at a

/-- Prefix induction splits a pair of parameters only when it straddles the next cut. -/
theorem telescope {L : ℝ} (p : Partition L) (h : ℝ → ℝ)
    (piece : ∀ j, ∀ s ∈ Icc (p.lo j) (p.hi j), ∀ t ∈ Icc (p.lo j) (p.hi j),
      |h s - h t| ≤ |s-t|) (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 L) :
    |h s - h t| ≤ |s-t| := by
  have aux (j : Fin (p.n+1)) : ∀ a b, 0 ≤ a → a ≤ b → b ≤ p.x j → |h a - h b| ≤ b-a := by
    induction j using Fin.induction with
    | zero =>
      rw [p.first]
      intro a b ha ab hb
      rw [le_antisymm ab (hb.trans ha)]
      simp
    | succ j ih =>
      change ∀ a b, 0 ≤ a → a ≤ b → b ≤ p.hi j → |h a - h b| ≤ b-a
      intro a b ha ab hb
      rcases le_total b (p.lo j) with le|le
      · exact ih a b ha ab le
      rcases le_total (p.lo j) a with lo|lo
      · simpa only [abs_of_nonpos (sub_nonpos.mpr ab),neg_sub] using
          piece j a ⟨lo,ab.trans hb⟩ b ⟨le,hb⟩
      have u := ih a (p.lo j) ha lo le_rfl
      have v := piece j _ ⟨le_rfl,le.trans hb⟩ _ ⟨le,hb⟩
      rw [abs_of_nonpos (sub_nonpos.mpr le),neg_sub] at v
      exact (abs_sub_le _ _ _).trans ((add_le_add u v).trans (by linarith))
  have full := aux (Fin.last p.n)
  rw [p.last] at full
  rcases le_total s t with hst|hst
  · rw [abs_of_nonpos (sub_nonpos.mpr hst),neg_sub]; exact full _ _ hs.1 hst ht.2
  rw [abs_sub_comm (h s),abs_of_nonneg (sub_nonneg.mpr hst)]
  exact full _ _ ht.1 hst hs.2

theorem shiftedMem {L : ℝ} (p : Partition L) (j : Fin p.n) {t : ℝ}
    (ht : t ∈ Icc 0 (p.width j)) : p.lo j + t ∈ Icc 0 L := by
  obtain ⟨a,_,b⟩ := I01.bounds p j
  exact ⟨add_nonneg a ht.1,(add_le_of_le_sub_left ht.2).trans b⟩

theorem pieceLip {A B : Atlas X} (P : Pieces A B) (h : X → ℝ) :
    A.EdgeLip h ↔ B.EdgeLip h := by
  rw [edgeIff,edgeIff]
  constructor
  · intro H i
    obtain ⟨⟨e,j⟩,rfl⟩ := P.index.surjective i
    apply (shortOrient _ h (P.rev e j)).mp
    intro s hs t ht
    rw [Chart.dom,orientLen,P.length_eq] at hs ht
    rw [P.eq_on _ _ _ hs,P.eq_on _ _ _ ht]
    have k := H e _ (shiftedMem _ j hs) _ (shiftedMem _ j ht)
    rwa [add_sub_add_left_eq_sub] at k
  intro H e
  apply telescope (P.cuts e) (fun s => h ((A.edge e).run s))
  intro j s hs t ht
  let p := P.cuts e
  have sub (r : ℝ) (hr : r ∈ Icc (p.lo j) (p.hi j)) : r-p.lo j ∈ Icc 0 (p.width j) :=
    ⟨sub_nonneg.mpr hr.1,sub_le_sub hr.2 le_rfl⟩
  have k := (shortOrient _ h (P.rev e j)).mpr (H (P.index ⟨e,j⟩))
  have dom (r : ℝ) (hr : r ∈ Icc (p.lo j) (p.hi j)) :
      r-p.lo j ∈ ((B.edge (P.index ⟨e,j⟩)).orient (P.rev e j)).dom := by
    rw [Chart.dom,orientLen,P.length_eq]; exact sub r hr
  have k' := k _ (dom s hs) _ (dom t ht)
  rw [P.eq_on e j _ (sub s hs),P.eq_on e j _ (sub t ht),sub_sub_sub_cancel_right] at k'
  simpa only [p,add_sub_cancel] using k'

theorem pieceMetric [MetricSpace X] {A B : Atlas X} (P : Pieces A B)
    (a : Linked A) (b : Linked B) : A.MetricByChains ↔ B.MetricByChains := by
  rw [characterize a,characterize b]
  unfold Atlas.LipTest
  simp only [pieceLip P]

end Geo
end TropicalRR
