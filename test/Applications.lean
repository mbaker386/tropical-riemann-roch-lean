import TropicalRR

open TropicalRR
universe u v
variable {X : Type u} [MetricSpace X]

-- selection
example (_g : IsMetricGraph X) (D : Divisor X) {I : Type v}
    [Fintype I] [Nonempty I] (p : I ↪ X) (m : I → ℕ) (_pos : ∀ i, 0 < m i)
    (_test : Test D (requests p m)) :
    ∃ w : I → ℝ, ∀ f : RationalFunction X, FiniteSection D f →
      ∀ i, (∀ j, f.val (p i) - w i ≤ f.val (p j) - w j) →
        (D + principal f) (p i) < (m i : ℤ) :=
  After026.selectionDirect _g D p m _pos _test
#print axioms TropicalRR.After026.selectionDirect
example (_g : IsMetricGraph X) (D : Divisor X) {I : Type v}
    [Fintype I] [Nonempty I] (p : I ↪ X) (m : I → ℕ) (_pos : ∀ i, 0 < m i)
    (_test : Test D (requests p m)) :
    ∃ w : I → ℝ, ∀ f : RationalFunction X, FiniteSection D f →
      ∀ i, (∀ j, f.val (p i) - w i ≤ f.val (p j) - w j) →
        (D + principal f) (p i) < (m i : ℤ) :=
  Next.selection _g D p m _pos _test
#print axioms TropicalRR.Next.selection

-- evaluationDimension_eq_rank_add_one
example (_g : IsMetricGraph X) (D : Divisor X) :
    h0 D = ↑(tau D) ∧
    (∃ F, MinTest D F ∧ degree F = rank D + 1 ∧ degree F = (tau D : ℤ)) ∧
    (EmptySystem D → h0 D = 0) ∧
    (¬ EmptySystem D → SampleSize (H0 D) (tau D)) :=
  After026.evaluationDimension_eq_rank_add_one _g D
#print axioms TropicalRR.After026.evaluationDimension_eq_rank_add_one

-- scalarStarEquiv
example (g : IsMetricGraph X) (D : Divisor X) :
    IsEvaluation (pointEvaluation D) ∧
    (∀ f : X → T, f ∈ Set.range (pointEvaluation D) ↔ ScalarSolution D f) ∧
    ∃ S : Submodule T (X → T), (S : Set (X → T)) = H0 (canonical g - D) ∧
      ∃ Φ : Dual (H1 D) ≃ₗ[T] S, ∀ a x, (Φ a).val x = a (pointClass D x) :=
  After036.scalarStarEquiv g D
#print axioms TropicalRR.After036.scalarStarEquiv

-- serreDuality
example (g : IsMetricGraph X) (D : Divisor X) :
    h1 D = h0 (canonical g - D) ∧
    ∃ S : Submodule T (X → T), (S : Set (X → T)) = H0 (canonical g - D) ∧
      IsEvaluation S.subtype ∧ IsEvaluation (pointEvaluation D) ∧
      IsEvaluation (doubleEvaluation S) ∧
      ∃ (m : S →ₗ[T] H1 D →ₗ[T] H1 (canonical g))
        (τ : H1 (canonical g) ≃ₗ[T] T)
        (Φ : S ≃ₗ[T] Dual (H1 D)) (Ψ : H1 D ≃ₗ[T] Dual S),
        (∀ s x, m s (pointClass D x) = s.val x • pointClass (canonical g) x) ∧
        (∀ x, τ (pointClass (canonical g) x) = 1) ∧
        (∀ c x, τ.symm c = c • pointClass (canonical g) x) ∧
        (∀ s a, Φ s a = τ (m s a) ∧ Ψ a s = τ (m s a)) ∧
        (∀ s x, pointEvaluation D (Φ s) x = s.val x) ∧
        (∀ x, Ψ (pointClass D x) = evaluation S x) ∧
        (∀ l x, pointEvaluation D (Ψ.dualMap l) x = l (evaluation S x)) ∧
        (∀ (U : Finset X) (c : X → T) (s : S),
          τ (m s (∑ y ∈ U, c y • pointClass D y)) = ∑ y ∈ U, c y * s.val y) :=
  After036.serreDuality g D
#print axioms TropicalRR.After036.serreDuality

-- empty_iff_exists_generic_nonpositive
example (M : Model X) (D : Divisor X)
    (_support : Supports M D) :
    EmptySystem D ↔ ∃ x : M.Height, Generic M x ∧ b M D x ≤ 0 :=
  Next.empty_iff_exists_generic_nonpositive M D _support
#print axioms TropicalRR.Next.empty_iff_exists_generic_nonpositive

-- moveDefectToVertices
example (G G' : Model X) (sub : Refines G' G) (D : Divisor X)
    (_fine : Supports G' D) (t : G'.Height) (_generic : Generic G' t) :
    ∃ u : G'.Height, Generic G' u ∧ Supports G (b G' D u) ∧
      degree (positivePart (b G' D u)) ≤ degree (positivePart (b G' D t)) ∧
      (Supports G D → Generic G (restrictHeight sub u) ∧
        b G D (restrictHeight sub u) = b G' D u) :=
  Next.moveDefectToVertices G G' sub D _fine t _generic
#print axioms TropicalRR.Next.moveDefectToVertices

-- indexFormula
example (g : IsMetricGraph X) (G : Model X) (D : Divisor X)
    (_supports : Supports G D) :
    ∃ i j : ℕ, h0 D = ↑i ∧ h1 D = ↑j ∧
      (i : ℤ) - (j : ℤ) = degree D + 1 - genus g ∧
      (∃ x : G.Height, Generic G x ∧ degree (positivePart (b G D x)) = ↑i ∧
        degree (negativePart (b G D x)) = ↑j) ∧
      (∀ x, Generic G x → ↑i ≤ degree (positivePart (b G D x)) ∧
        ↑j ≤ degree (negativePart (b G D x))) ∧
      (∀ x, IsMinimum G (fun y => degree (positivePart (b G D y))) x ↔
        IsMinimum G (fun y => degree (negativePart (b G D y))) x) :=
  After036.indexFormula g G D _supports
#print axioms TropicalRR.After036.indexFormula

-- riemannRoch
example (g : IsMetricGraph X) (D : Divisor X) :
    rank D - rank (canonical g - D) = degree D + 1 - genus g :=
  After036.riemannRoch g D
#print axioms TropicalRR.After036.riemannRoch
example (g : IsMetricGraph X) (D : Divisor X) :
    rank D - rank (canonical g - D) = degree D + 1 - genus g :=
  After026.rankFormulaFromHeights g D
#print axioms TropicalRR.After026.rankFormulaFromHeights

-- vertices_rankDetermining
example (G : Model X) :
    RankDetermining (↑G.verts : Set X) :=
  Next.vertices_rankDetermining G
#print axioms TropicalRR.Next.vertices_rankDetermining

-- complementaryTestDivisors
example (g : IsMetricGraph X) (D E : Divisor X)
    (A : Set X) (_least : MinTest D E) (_rd : RankDetermining A) :
    ∃ F : Divisor X, MinTest (canonical g - D) F ∧ supp F ⊆ A ∧
      Disjoint (supp E) (supp F) ∧ degree (D - E + F) = genus g - 1 ∧
      EmptySystem (D - E + F) ∧
      ∀ G : Model X, Supports G D → Supports G E → Supports G F →
        ∃ y : G.Height, Generic G y ∧
          positivePart (b G D y) = E ∧ negativePart (b G D y) = F :=
  After036.complementaryTestDivisors g D E A _least _rd
#print axioms TropicalRR.After036.complementaryTestDivisors

-- unitLength_rank_eq
example (G : Model X) (_lengths : UnitLength G) (A : G.Vertex → ℤ) :
    (incidence G).discreteRank A = rank (liftVertices G A) :=
  After044.unitLength_rank_eq G _lengths A
#print axioms TropicalRR.After044.unitLength_rank_eq

-- genericNu_iff_orientation
example (G : Model X) (_lengths : UnitLength G)
    (A : G.Vertex → ℤ) :
    (∃ x : G.Height, Generic G x ∧ nu G x = A) ↔
      ∃ (r : G.Edge → Bool) (z : G.Vertex → ℤ), (incidence G).Acyclic r ∧
        ∀ v, A v = (incidence G).indegree r v - 1 - (incidence G).laplacian z v :=
  After044.genericNu_iff_orientation G _lengths A
#print axioms TropicalRR.After044.genericNu_iff_orientation

example :
  (
  ∀ {X : Type u} [MetricSpace X], IsMetricGraph X → ∀ D : Divisor X,
    h0 D = (tau D : ℕ∞) ∧
    (∃ E, MinTest D E ∧ degree E = rank D + 1 ∧ degree E = (tau D : ℤ)) ∧
    (EmptySystem D → h0 D = 0) ∧ (¬EmptySystem D → SampleSize (H0 D) (tau D))) ∧
  (
  ∀ {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X),
    h1 D = h0 (canonical g - D) ∧
    ∃ R : Submodule T (X → T), (↑R : Set (X → T)) = H0 (canonical g - D) ∧
      IsEvaluation R.subtype ∧ IsEvaluation (pointEvaluation D) ∧
      IsEvaluation (doubleEvaluation R) ∧
      ∃ (mul : R →ₗ[T] H1 D →ₗ[T] H1 (canonical g))
        (tr : H1 (canonical g) ≃ₗ[T] T)
        (left : R ≃ₗ[T] Dual (H1 D)) (right : H1 D ≃ₗ[T] Dual R),
        (∀ f x, mul f (pointClass D x) = f.val x • pointClass (canonical g) x) ∧
        (∀ x, tr (pointClass (canonical g) x) = 1) ∧
        (∀ a x, tr.symm a = a • pointClass (canonical g) x) ∧
        (∀ f α, left f α = tr (mul f α) ∧ right α f = tr (mul f α)) ∧
        (∀ f x, pointEvaluation D (left f) x = f.val x) ∧
        (∀ x, right (pointClass D x) = evaluation R x) ∧
        (∀ Λ x, pointEvaluation D (right.dualMap Λ) x = Λ (evaluation R x)) ∧
        (∀ (A : Finset X) (a : X → T) (f : R),
          tr (mul f (∑ x ∈ A, a x • pointClass D x)) = ∑ x ∈ A, a x * f.val x)) :=
  @After036.mainTheorem.{u}
#print axioms TropicalRR.After036.mainTheorem

example :
  ∀ {Y : Type u} [MetricSpace Y] (graph : IsMetricGraph Y) (E : Divisor Y)
    (a : Y → T), (∀ U : Star E, U.restrict a ∈ U.regular) →
    ∀ V : Star (canonical graph - E),
      (extend a).comp V.delete = (extend a).comp V.keep :=
  @regularEqualizes.{u}
#print axioms TropicalRR.regularEqualizes

example :
  ∀ {Y : Type u} [MetricSpace Y] (graph : IsMetricGraph Y) (E : Divisor Y)
    (a : Y → T), (∀ U : Star E, U.restrict a ∈ U.regular) →
    ∃! L : H1 (canonical graph - E) →ₗ[T] T,
      ∀ y : Y, L (pointClass (canonical graph - E) y) = a y :=
  @regularDescent.{u}
#print axioms TropicalRR.regularDescent

example :
  ∀ {Y : Type u} [MetricSpace Y], IsMetricGraph Y → ∀ (E : Divisor Y)
    (a : Y → T), (∀ U : Star E, U.restrict a ∈ U.regular) → a ∈ H0 E :=
  @allStarsSection.{u}
#print axioms TropicalRR.allStarsSection

example :
  ∀ {Y : Type u} [MetricSpace Y], IsMetricGraph Y → ∀ E : Divisor Y,
    (∀ s, s ∈ H0 E → ∀ U : Star E, U.restrict s ∈ U.regular) ∧
    ∀ H : (U : Star E) → U.region → T,
      (∀ U, H U ∈ U.regular) →
      (∀ U V, ∀ (p : U.region) (q : V.region), p.val = q.val → H U p = H V q) →
      ∃! s : Y → T, s ∈ H0 E ∧ ∀ U, U.restrict s = H U :=
  @gluingViaDuality.{u}
#print axioms TropicalRR.gluingViaDuality

example :
  ∀ {Y : Type u} [MetricSpace Y], IsMetricGraph Y → ∀ E : Divisor Y,
    (∀ s, s ∈ H0 E → ∀ U : Star E, U.restrict s ∈ U.regular) ∧
    ∀ H : (U : Star E) → U.region → T,
      (∀ U, H U ∈ U.regular) →
      (∀ U V, ∀ (p : U.region) (q : V.region), p.val = q.val → H U p = H V q) →
      ∃! s : Y → T, s ∈ H0 E ∧ ∀ U, U.restrict s = H U :=
  @After044.gluing.{u}
#print axioms TropicalRR.After044.gluing

-- The two finite dimensions and their signed difference.
example :
  ∀ {Y : Type u} [MetricSpace Y] (graph : IsMetricGraph Y) (E : Divisor Y),
    ∃ a b : ℕ, h0 E = (a : ℕ∞) ∧ h1 E = (b : ℕ∞) ∧
      (a : ℤ) - (b : ℤ) = degree E + 1 - genus graph :=
  @TropicalRR.eulerCharacteristic.{u}
#print axioms TropicalRR.eulerCharacteristic
