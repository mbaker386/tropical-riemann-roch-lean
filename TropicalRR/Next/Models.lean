module
public import TropicalRR.Next.Counts
public import TropicalRR.Proofs.Geometry.Refine
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TropicalRR.Next
open Set Geo
open scoped Classical
universe u v
variable {X : Type u}

variable [MetricSpace X] (M : Model X)

theorem pathColor (c d : X → Bool) (same : ∀ e, (c (M.edge e).src = c (M.edge e).dst) ↔
    (d (M.edge e).src = d (M.edge e).dst)) {x y : X}
    (h : Relation.ReflTransGen M.Adj x y) (h0 : c x = d x) : c y = d y := by
  induction h with
  | refl => exact h0
  | tail _ step ih =>
    have stepBit (a b a' b' : Bool) (q : a = a' ) (k : a = b ↔ a' = b') : b = b' := by
      subst a'
      cases a <;> cases b <;> cases b' <;> simp_all
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step
    · exact stepBit _ _ _ _ ih (same e)
    exact stepBit _ _ _ _ ih (eq_comm.trans ((same e).trans eq_comm))

theorem genusNonneg : 0 ≤ genusOn M := by
  let x := M.start ⟨0,M.nonempty⟩
  let f (c : M.Vertex → Bool) (z : X) := if h : z ∈ M.verts then c ⟨z,h⟩ else false
  let code (c : M.Vertex → Bool) : Bool × (M.Edge → Bool) :=
    (f c x.val,fun e => decide (f c (M.edge e).src = f c (M.edge e).dst))
  have inj : Function.Injective code := by
    intro c d eq
    have same (e : M.Edge) : (f c (M.edge e).src = f c (M.edge e).dst) ↔
        (f d (M.edge e).src = f d (M.edge e).dst) := by
      have h := congrFun (congrArg Prod.snd eq) e
      simp only [code,decide_eq_decide] at h
      exact h
    funext y
    have h := pathColor M (f c) (f d) same (M.connected _ x.property _ y.property)
      (congrArg Prod.fst eq)
    simpa [f,y.property] using h
  have bound := Fintype.card_le_of_injective code inj
  have b : 2 ^ M.verts.card ≤ (2:ℕ) ^ (M.size+1) := by
    simpa [Fintype.card_fun,Model.Vertex,Model.Edge,pow_succ,mul_comm] using bound
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp b
  unfold genusOn
  omega

theorem sumPieces {N : Model X} (C : CutData M N) {A : Type v} [AddCommMonoid A]
    (f : N.Edge → A) : (∑ i, f i) = ∑ e, ∑ j, f (C.index ⟨e,j⟩) := by
  rw [← Equiv.sum_comp C.index f,Fintype.sum_sigma]

theorem totalLength (N : Model X) (C : CutData M N) :
    (∑ i, (N.edge i).len) = ∑ e, (M.edge e).len := by
  rw [sumPieces M C]
  exact Finset.sum_congr rfl (fun e _ => sumLength C e)

theorem modelInvariants :
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (M N : Model X),
    genus g = genusOn M ∧ 0 ≤ genus g ∧ canonical g = canonicalOn M ∧
    Supports M (canonical g) ∧ degree (canonical g) = 2 * genus g - 2 ∧
    (∑ e : M.Edge, (M.edge e).len) = (∑ e : N.Edge, (N.edge e).len) ∧
    0 < (∑ e : M.Edge, (M.edge e).len) ∧
    ∀ x, M.valence x = N.valence x ∧
      canonical g x = (M.valence x : ℤ) - 2 ∧ 0 < M.valence x ∧
      (Branch x ↔ 3 ≤ M.valence x) ∧
      (∃ c : Fin (M.valence x) → Chart X, Directions x c) ∧
      (∀ n (c : Fin n → Chart X), Directions x c → n = M.valence x) := by
  intro X _ g M N
  have gg : genus g = genusOn M := genusEq _ _
  have ck : canonical g = canonicalOn M := canonEq _ _
  rw [gg,ck]
  refine ⟨rfl,genusNonneg M,rfl,canonSupport M,canonDegree M,?_,?_,?_⟩
  · obtain ⟨P,_,⟨C⟩,⟨D⟩⟩ := commonRefinement M N
    exact (totalLength M P C).symm.trans (totalLength N P D)
  · exact Finset.sum_pos (fun e _ => (M.edge e).pos)
      ⟨⟨0,M.nonempty⟩,Finset.mem_univ _⟩
  intro x
  refine ⟨valenceEq M N x,canonCoeff M x,?_⟩
  obtain ⟨P,v,_⟩ := cut M {x}
  have h : x ∈ P.verts := by simp [v]
  rw [markValence M P x h]
  let _ := hasEnd h
  exact ⟨Nat.card_pos,branchNumber h,allEnds h,fun _ _ => directionsNumber h⟩

end TropicalRR.Next
