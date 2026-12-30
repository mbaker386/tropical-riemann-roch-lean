# Theorem guide

Use `import TropicalRR` and `open TropicalRR`. The names below are relative to that namespace. Numbering follows Matthew Baker’s *Revisiting the tropical Riemann–Roch theorem*.

## From sections to rank

The underlying [metric space](TropicalRR/Geometry/Charts.lean) stays fixed when an edge is subdivided. Tropical addition is minimum. The scalar `0 : T` is infinity, and `1 : T` is real zero.

| Lean name | Mathematical meaning |
|---|---|
| [`H0`](TropicalRR/Sections.lean) | The set of global sections, consisting of the identically infinite section and the tropicalizations of rational functions $f$ with $D+\operatorname{div}(f)\ge 0$. The [principal divisor](TropicalRR/Divisors.lean) uses the negative sum of outgoing slopes. |
| [`Next.sectionModule`](TropicalRR/Next/Systems.lean) | Supplies a tropical submodule with underlying set $H^0(D)$ and its evaluation embedding. |
| [`SampleSize`](TropicalRR/Tropical.lean) | For $k>0$ there is a fixed finite section $u$ such that, outside any prescribed finite set, one can choose $k$ distinct points where testing $u\le f$ suffices to conclude $u\le f$ everywhere for every section $f$ in the family. |
| [`evaluationDimension`](TropicalRR/Tropical.lean), [`h0`](TropicalRR/Sections.lean) | The dimension is zero for the zero module. Otherwise it is the least such sample size, or infinity if none works. Evaluations are indexed by points even when two points induce the same functional. Applying this definition to $H^0(D)$ gives $h^0(D)$. |
| [`pointEvaluation`](TropicalRR/Stars.lean), [`h1`](TropicalRR/Stars.lean) | Star relations and separation define $H^1(D)$. A functional $\lambda$ on it gives the function $x\mapsto\lambda(e_x^D)$. The evaluation dimension of the image is $h^1(D)$. |
| [`tau`](TropicalRR/Divisors.lean), [`rank`](TropicalRR/Divisors.lean) | The least degree of an effective divisor $E$ for which $D-E$ has no finite section is $\tau(D)$. [Attainment](TropicalRR/Next/Rank.lean) gives a witness. In Lean, `rank D = (tau D : ℤ) - 1`, so an empty linear system has rank $-1$. |

## Main results and examples

| Paper | Lean declaration | Source |
|---|---|---|
| Abstract, Euler characteristic | `eulerCharacteristic` | [Euler characteristic](TropicalRR/EulerCharacteristic.lean) |
| Theorem 1.2, dimension and duality | `After036.mainTheorem` | [Main theorem](TropicalRR/Phase06/Main.lean) |
| Example 2.1, the interval and a circle with a tail | `After036.tailExample` | [Why evaluations matter](TropicalRR/Phase06/TailExample.lean) |
| Theorem 3.1, evaluation dimension equals rank plus one | `After026.evaluationDimension_eq_rank_add_one` | [Dimension](TropicalRR/Phase05/Dimension.lean) |
| Lemma 3.3, monotone covers | `monotoneCovers` | [Open covers](TropicalRR/Proofs/Covers.lean) |
| Lemma 3.4, selection for complete linear systems | `After026.selectionDirect`, `Next.selection` | [Direct argument](TropicalRR/Phase05/Direct.lean) and [height argument after Lemma 5.3](TropicalRR/Next/Selection.lean) |
| Proposition 3.5, dimension bounds for tropical linear series | `After026.series` | [Linear series](TropicalRR/Phase05/Series.lean) |
| Lemma 4.3, image of point evaluation and scalar duality | `After036.dualImage`, `After036.scalarStarEquiv` | [Point classes](TropicalRR/Phase06/Scalar.lean) |
| Theorem 4.4, Serre duality via the residue pairing | `After036.serreDuality` | [Duality](TropicalRR/Phase06/Duality.lean) |
| After Example 4.5 — Failure of finite generation for $H^1(K-2(p))$ on the interval. | `After036.generationExample` | [Point classes for one and two chips](TropicalRR/Phase06/Generation.lean) |
| Theorem 5.1, simultaneous minima and the signed index | `After036.indexFormula` | [Index](TropicalRR/Phase06/Index.lean) |
| Riemann–Roch via the index | `After036.riemannRoch` | [Cohomological proof](TropicalRR/Phase06/RiemannRoch.lean) |
| Riemann–Roch via a minimizing height | `After026.rankFormulaFromHeights` | [Numerical proof](TropicalRR/Phase05/Numerical.lean) |
| Theorem 5.5, Luo’s rank-determining vertices | `Next.vertices_rankDetermining` | [Vertices](TropicalRR/Next/Vertices.lean) |
| Theorem 5.6, complementary test divisors | `After036.complementaryTestDivisors` | [Partner construction](TropicalRR/Phase06/PartnerRealization.lean) |
| §6, finite loopless graphs with unit edge lengths | `After044.unitLength_rank_eq`, `After044.presentationRank` | [Rank on a model and on a finite presentation](TropicalRR/Phase07/Rank.lean) |

## Two proofs of the rank identity

The first proof uses the index formula, $h^0(D)=r(D)+1$ and $h^1(D)=h^0(K-D)$. The Euler characteristic theorem extracts the two finite dimensions and their signed difference directly from Theorem 5.1 on a [supporting refinement](TropicalRR/Next/Divisor.lean).

The second proof [chooses a generic height](TropicalRR/Next/Vertices.lean) for which the positive and negative parts of the **same defect** $b(D,t)$ are simultaneously minimum test divisors for $D$ and $K-D$, respectively. Genericity alone does not imply minimality. Their degrees are $r(D)+1$ and $r(K-D)+1$. Subtracting gives the degree of the defect, hence the rank identity without duality.

## Local sections and gluing

| Paper | Lean declaration | Source |
|---|---|---|
| §A.1, principal parts | `After044.localExactness` | [Factorization](TropicalRR/Phase07/Fibers.lean) |
| Proposition A.1, direct gluing | `After044.gluing` | [Compatible families](TropicalRR/Phase07/Families.lean) |
| Proposition A.1, coequalizers | `After044.coequalizers` | [Separated quotient](TropicalRR/Phase07/Coequalizer.lean) |
| Proposition A.1, complementary stars | `regularEqualizes` | [Local pairing](TropicalRR/Phase08/LocalPairing.lean) |
| Proposition A.1, second gluing proof | `regularDescent`, `allStarsSection`, `gluingViaDuality` | [Descent and recovery](TropicalRR/Phase08/Descent.lean) |
| §A.3, global criterion | `After044.globalFromLocal` | [Local regularity](TropicalRR/Phase07/LocalGlobal.lean) |
| §A.3, covariant maps and full open | `After044.covariance`, `After044.wholeOpen` | [Open sets](TropicalRR/Phase07/OpenMaps.lean) and [full open](TropicalRR/Phase07/ExtremeOpens.lean) |

Direct gluing uses compactness to assemble finitely many linear pieces. The second proof tests a compatible family against [local pairs](TropicalRR/Local.lean) on complementary stars. A nonpositive combined slope bounds a boundary term. Descent to the separated quotient and Lemma 4.3 give a global section.
