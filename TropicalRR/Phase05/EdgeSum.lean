module
public import TropicalRR.Phase05.Pairing
public import TropicalRR.Next.Chord
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open Geo TropicalRR.Interval I01
variable {c : Chart X} {f : ℝ → ℝ} {D : Divisor X}

theorem endDiff {L : ℝ} (p : Partition L) {A : Type v} [AddCommGroup A] (v : ℝ → A) :
    ∑ i : Fin p.n, (v (p.hi i) - v (p.lo i)) = v L - v 0 := by
  let g := fun i => v (p.x i)
  have h := (Fin.sum_univ_succ g).symm.trans (Fin.sum_univ_castSucc g)
  change ∑ i : Fin p.n, (g i.succ - g i.castSucc) = _
  rw [Finset.sum_sub_distrib,show v L = g (Fin.last p.n) by simp [g,p.last]]
  have eq : v 0 = g 0 := by simp [g,p.first]
  rw [eq,sub_eq_sub_iff_add_eq_add,add_comm _ (g 0),h]
  exact add_comm _ _

theorem minIncrement {a b : ℝ} (ab : a ≤ b) (m : ℤ)
    (u : ∀ t ∈ Icc a b, f t = f a + m*(t-a)) (s : ℝ) :
    (m:ℝ) * min s b - m * min s a = f (min s b) - f (min s a) := by
  rcases le_total s a with h|h
  · rw [min_eq_left h,min_eq_left (h.trans ab),sub_self,sub_self]
  rw [min_eq_right h,u _ ⟨le_min h ab,min_le_right _ _⟩]
  ring

theorem recoverEdge (hD : HasPieceDivisor c f D)
    (z : X → ℝ) (inv : ∀ t ∈ c.dom, z (c.run t) = t) (s : ℝ) (hs : s ∈ c.dom) :
    pair (fun x => min s (z x)) D = f s - f 0 := by
  obtain ⟨p,m,a,rfl⟩ := hD
  rw [pieceDivisor,map_sum]
  have k := endDiff p (fun t => f (min s t))
  rw [min_eq_left hs.2,min_eq_right hs.1] at k
  refine Eq.trans (Finset.sum_congr rfl ?_) k
  intro i _
  obtain ⟨l,lt,r⟩ := bounds p i
  rw [contribution,map_sub,pairSingle,pairSingle,inv _ ⟨l.trans lt.le,r⟩,inv _ ⟨l,lt.le.trans r⟩]
  exact minIncrement lt.le (m i) (a i) s

def padded (c : Chart X) (N : ℕ) : Divisor X :=
  Finsupp.single c.src (N:ℤ) + Finsupp.single c.dst (N:ℤ)

def drops (a : ℝ) (N : ℕ) (t : Fin (2*N) → ℝ) (s : ℝ) : ℝ :=
  a - (N:ℝ)*s + ∑ j, min s (t j)

theorem edgeSlots (hc : InjOn c.run c.dom) (hD : HasPieceDivisor c f D)
    (N : ℕ) (pos : Effective (D + padded c N)) :
    ∃ t : Fin (2*N) → ℝ, (∀ j, t j ∈ c.dom) ∧
      (∀ s ∈ c.dom, f s = drops (f 0) N t s) ∧
      D = (∑ j, point (c.run (t j))) - padded c N := by
  have deg : degree (D + padded c N) = (↑(2*N) : ℤ) := by
    obtain ⟨p,m,_,rfl⟩ := hD
    simp [degree,pieceDivisor,contribution,padded]
    omega
  obtain ⟨p,hp⟩ := enumerate pos deg
  have on (j : Fin (2*N)) : p j ∈ c.closedArc := by
    by_contra n
    have a : point (p j) ≤ D + padded c N := by
      rw [hp]
      exact Finset.single_le_sum (f := fun i => point (p i)) (fun i _ => pointNonneg _) (Finset.mem_univ j)
    have l : c.src ≠ p j := fun e => n ⟨0,zeroDom _,e⟩
    have r : c.dst ≠ p j := fun e => n ⟨_,lenDom _,e⟩
    have g := a (p j)
    simp [point,padded,outside hD n,l,r] at g
  choose t ht et using (show ∀ j, ∃ u ∈ c.dom, c.run u = p j from on)
  simp_rw [← et] at hp
  refine ⟨t,ht,?_,eq_sub_of_add_eq hp⟩
  intro s hs
  let z (x : X) := if h : x ∈ c.closedArc then Classical.choose h else 0
  have inv (u : ℝ) (hu : u ∈ c.dom) : z (c.run u) = u := by
    have h : c.run u ∈ c.closedArc := ⟨_,hu,rfl⟩
    unfold z
    rw [dite_eq_left h]
    exact hc (Classical.choose_spec h).1 hu (Classical.choose_spec h).2
  have w := congrArg (pair (fun x => min s (z x))) hp
  rw [map_add,recoverEdge hD z inv s hs,padded,map_add,pairSingle,pairSingle,
      Chart.src,Chart.dst,inv _ (zeroDom _),inv _ (lenDom _),min_eq_right hs.1,
      min_eq_left hs.2,map_sum] at w
  simp only [pairPoint,inv _ (ht _),Int.cast_natCast] at w
  unfold drops
  linarith

end TropicalRR.After026
