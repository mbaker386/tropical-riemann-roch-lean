module
public import TropicalRR.Phase05.SeriesData
public import TropicalRR.Phase05.Bounds

@[expose] public section
noncomputable section
namespace TropicalRR.After026
open Set Next
open scoped Classical
universe u v w
variable {X : Type u}

open scoped UniformConvergence
variable [MetricSpace X] {D : Divisor X} {M : Submodule T (X → T)} {q : X}

theorem normSub (sub : (M : Set (X → T)) ⊆ H0 D) :
    normalized D M q ⊆ normalized D (H0 D) q := by
  rintro _ ⟨f,h,m,z,rfl⟩
  exact ⟨f,h,sub m,z,rfl⟩

theorem continuousRestrict {P : Type v} [TopologicalSpace P] {A B : Set P} (f : P → ℝ)
    (h : A ⊆ B) (c : Continuous fun w : ↥B => f w.val) :
    Continuous fun w : ↥A => f w.val := by
  rw [← show B.domRestrict f = (fun w : ↥B => f w.val) from rfl,← continuousOn_iff_continuous_domRestrict] at c
  exact continuousOn_iff_continuous_domRestrict.mp (c.mono h)

theorem testContinuous (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D)
    (q : X) (h : X → ℝ) (c : Continuous h) :
    Continuous (fun w : ↥(normalized D M q) => pair h (chips D w.val)) :=
  continuousRestrict (fun u => pair h (chips D u)) (normSub sub) (weakContinuous D q g h c)

theorem sliceCenter (g : IsMetricGraph X) (q : X) {f : RationalFunction X} (h : FiniteSection D f)
    (m : tropicalize f.val ∈ M) :
    center q (UniformFun.ofFun f.val) ∈ normalized D M q := by
  obtain ⟨k,v,_,p⟩ := shiftFinite g f h (-f.val q)
  have eq : k.val = fun x => f.val x - f.val q := funext v
  exact ⟨k,p,eq.symm ▸ minusMem m _,by rw [v,add_neg_cancel],congrArg UniformFun.ofFun eq⟩

theorem closedRequests {P : Type v} [TopologicalSpace P]
    (g : IsMetricGraph X) (sub : (M : Set (X → T)) ⊆ H0 D) (q : X)
    (r : P → Divisor X) (c : ∀ h, Continuous h → Continuous fun p => pair h (r p)) :
    IsClosed {w : P × ↥(normalized D M q) | r w.1 ≤ chips D w.2.val} := by
  have eq (A B : Divisor X) : A ≤ B ↔ Effective (B - A) := sub_nonneg.symm
  simp only [eq,effectiveTests,map_sub]
  apply closedAll
  intro h
  apply closedAll
  intro hc
  apply closedAll
  intro _
  exact isClosed_le continuous_const (((testContinuous g sub q h hc).comp continuous_snd).sub
    ((c h hc).comp continuous_fst))

theorem closedIncidence :
  ∀ {Y : Type u} [MetricSpace Y], IsMetricGraph Y → ∀ (D : Divisor Y)
    (M : Submodule T (Y → T)), (M : Set (Y → T)) ⊆ H0 D →
    (∃ q, IsCompact (normalized D M q)) →
    ∀ {I : Type v} [Fintype I] (m : I → ℕ),
      IsClosed {p : I → Y | ∃ f : RationalFunction Y, FiniteSection D f ∧
        tropicalize f.val ∈ M ∧ (∑ i, Finsupp.single (p i) (m i : ℤ)) ≤ D + principal f} := by
  rintro Y _ g D M sub ⟨q,compact⟩ I _ m
  let _ := isCompact_iff_compactSpace.mp compact
  let r (p : I → Y) : Divisor Y := ∑ i, Finsupp.single (p i) (m i : ℤ)
  have c (h : Y → ℝ) (hc : Continuous h) : Continuous (fun p => pair h (r p)) := by
    simp only [r,map_sum,pairSingle]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (hc.comp (continuous_apply i)))
  have a := isClosedMap_fst_of_compactSpace _ (closedRequests g sub q r c)
  refine Eq.mp (congrArg IsClosed ?_) a
  ext p
  constructor
  · rintro ⟨⟨p,w⟩,e,rfl⟩
    obtain ⟨f,h,m,_,u⟩ := w.property
    change r p ≤ chips D w.val at e
    rw [← u,chipsEq] at e
    exact ⟨f,h,m,e⟩
  rintro ⟨f,h,m,e⟩
  refine ⟨⟨p,⟨_,sliceCenter g q h m⟩⟩,?_,rfl⟩
  change r p ≤ chips D (center q (UniformFun.ofFun f.val))
  rw [(centerMem g q f h).2]
  exact e

end TropicalRR.After026
