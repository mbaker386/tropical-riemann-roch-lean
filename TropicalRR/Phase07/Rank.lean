module
public import TropicalRR.Phase07.Unit
public import TropicalRR.Next.Vertices

@[expose] public section
noncomputable section
namespace TropicalRR.After044
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

variable [MetricSpace X] {M : Model X}

theorem liftDegree (A : M.Vertex → ℤ) : degree (liftVertices M A) = ∑ v, A v := by
  rw [vertexSum (liftSupport A)]
  simp only [liftValue]

theorem liftTest (u : UnitLength M) (A B : M.Vertex → ℤ) :
    (incidence M).discreteTest A B ↔ Test (liftVertices M A) (liftVertices M B) := by
  have sub : liftVertices M (A - B) = liftVertices M A - liftVertices M B := by
    apply onVerts (liftSupport _) (supportSub (liftSupport _) (liftSupport _))
    intro x
    rw [liftValue,Finsupp.sub_apply,liftValue,liftValue]
    rfl
  rw [Incidence.discreteTest,Test,unitEmpty M u,sub]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h x
    change 0 ≤ liftVertices M B x
    by_cases hx : x ∈ M.verts
    · exact (h ⟨x,hx⟩).trans_eq (liftValue B ⟨x,hx⟩).symm
    exact le_of_eq (supportIff.mp (liftSupport B) x hx).symm
  intro h v
  exact (h v.val).trans_eq (liftValue B v)

theorem unitLength_rank_eq :
  ∀ {Y : Type u} [MetricSpace Y] (G : Model Y), UnitLength G →
    ∀ A : G.Vertex → ℤ, (incidence G).discreteRank A = rank (liftVertices G A) := by
  intro Y _ G u A
  obtain ⟨B,hb,d,lower⟩ := discreteMinimum G A
  obtain ⟨E,minE,s⟩ := vertices_rankDetermining G (liftVertices G A)
  let C := fun x : G.Vertex => E x.val
  have eq : liftVertices G C = E := onVerts (liftSupport C) s (liftValue C)
  have hc : (incidence G).discreteTest A C := (liftTest u A C).mpr (eq.symm ▸ minE.1)
  obtain ⟨F,minF,degF⟩ := testAttained ⟨G⟩ (liftVertices G A)
  have hi := minF.2 _ ((liftTest u A B).mp hb)
  rw [liftDegree] at hi
  have lo := lower C hc
  rw [← liftDegree C,eq] at lo
  have w := minE.2 F minF.1
  unfold rank
  omega

variable {V W : Type u} {E F : Type v} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

theorem relabelRank (G : Incidence V E) (H : Incidence W F)
    (v : V ≃ W) (e : E ≃ F)
    (h : ∀ i, H.src (e i) = v (G.src i) ∧ H.dst (e i) = v (G.dst i)) (A : V → ℤ) :
    G.discreteRank A = H.discreteRank (A ∘ v.symm) := by
  let p : (V → ℤ) ≃ (W → ℤ) := v.arrowCongr (Equiv.refl ℤ)
  have pv (a : V → ℤ) (x : V) : p a (v x) = a x := by
    change a (v.symm (v x)) = _
    rw [v.symm_apply_apply]
  have lap (a : V → ℤ) (x : V) : H.laplacian (p a) (v x) = G.laplacian a x := by
    unfold Incidence.laplacian
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    simp only [(h i).1,(h i).2,pv,Equiv.apply_eq_iff_eq]
  have test (B : V → ℤ) : H.discreteTest (p A) (p B) ↔ G.discreteTest A B := by
    unfold Incidence.discreteTest Incidence.discreteEmpty
    refine and_congr ?_ (not_congr ?_)
    · change (∀ x, 0 ≤ p B x) ↔ ∀ x, 0 ≤ B x
      rw [← v.forall_congr_right]
      simp only [pv]
    rw [← p.exists_congr_right]
    apply exists_congr
    intro a
    rw [← v.forall_congr_right]
    simp only [Pi.sub_apply,pv,lap]
  have same : {k : ℕ | ∃ B, H.discreteTest (p A) B ∧ (∑ x, B x) = (k:ℤ)} =
      {k : ℕ | ∃ B, G.discreteTest A B ∧ (∑ x, B x) = (k:ℤ)} := by
    ext k
    simp only [mem_ofPred_eq]
    rw [← p.exists_congr_right]
    apply exists_congr
    intro B
    rw [test,← v.sum_comp]
    simp only [pv]
  change _ = H.discreteRank (p A)
  rw [Incidence.discreteRank,Incidence.discreteRank,same]

theorem presentationRank :
  ∀ P : Presentation, (∀ e, P.tail e ≠ P.head e) → (∀ e, P.len e = 1) →
    ∃ (_m : MetricSpace P.Point) (M : Model P.Point),
      M.toAtlas = P.atlas ∧ UnitLength M ∧
      ∃ (v : Fin P.nv ≃ M.Vertex) (e : Fin P.ne ≃ M.Edge),
        (∀ i, (v i).val = Presentation.Point.vertex i) ∧
        (∀ i, M.start (e i) = v (P.tail i) ∧ M.finish (e i) = v (P.head i)) ∧
        ∀ A : Fin P.nv → ℤ,
          (Incidence.mk P.tail P.head).discreteRank A = rank (liftVertices M (A ∘ v.symm)) := by
  intro P l u
  obtain ⟨m,M,r,w,v,e,a,_,h⟩ := unitRealization P l u
  refine ⟨m,M,r,w,v,e,a,h,fun A => ?_⟩
  exact (relabelRank ⟨P.tail,P.head⟩ (incidence M) v e h A).trans
    (unitLength_rank_eq M w _)

end TropicalRR.After044
