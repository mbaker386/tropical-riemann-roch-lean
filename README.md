# Tropical Riemann–Roch in Lean 4

[![Verify](https://github.com/mbaker386/tropical-riemann-roch-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/mbaker386/tropical-riemann-roch-lean/actions/workflows/verify.yml)

How many pointwise inequalities imply all the others? Fix a finite global section $u$ of a divisor $D$ on a metric graph. We want to choose $k$ distinct points so that, for every global section $f$, the inequalities $f \ge u$ at those points imply $f \ge u$ everywhere. We must be able to avoid any prescribed finite set of points while keeping $u$ fixed.

The least $k$ for which some $u$ works is the **evaluation dimension** $h^0(D)$. We set $h^0(D)=0$ if there is no finite global section. How does it change when we replace $D$ by $K-D$?

For a compact connected metric graph of positive total length and genus $g$, the **Euler characteristic** and **rank** satisfy

$$h^0(D)-h^1(D)=\deg D+1-g,$$

$$r(D)-r(K-D)=\deg D+1-g.$$

The first identity is [`eulerCharacteristic`](TropicalRR/EulerCharacteristic.lean). Evaluation dimensions take values in the extended natural numbers, which include infinity. The theorem gives finite natural numbers $p=h^0(D)$ and $q=h^1(D)$ and subtracts them in $\mathbb{Z}$ so the answer can be negative. [Evaluation dimension](TropicalRR/Phase05/Dimension.lean) gives $h^0(D)=r(D)+1$, and [duality](TropicalRR/Phase06/Scalar.lean) gives $h^1(D)=h^0(K-D)$. Together they turn the first identity into the second.

## Quick start

Use Git, Bash and [Lean 4.35.0](lean-toolchain) with Lake. Elan can fetch the pinned toolchain. For a first build, run both commands from the project root.

```sh
lake exe cache get
bash scripts/verify.sh
```

The first command fetches the matching Mathlib build cache. The verification script runs `lake build` and the tests. See [Verification](VERIFICATION.md) for the exact checks and dependencies.

## A proof you can run

After building, you can optionally run the example on its own.

```sh
lake env lean test/Smoke.lean
```

[`After036.dualImage`](TropicalRR/Phase06/Scalar.lean) says that evaluating linear functionals on the point classes of $H^1(D)$ gives exactly the global sections of $K-D$.

```lean
import TropicalRR

open TropicalRR
universe u

example {X : Type u} [MetricSpace X] (g : IsMetricGraph X) (D : Divisor X) :
    h1 D = h0 (canonical g - D) := by
  unfold h1 h0
  rw [After036.dualImage g D]

#check eulerCharacteristic
#check After036.mainTheorem
#check After036.serreDuality
#check After036.riemannRoch
#check After026.rankFormulaFromHeights
#check gluingViaDuality
```

The [example](test/Smoke.lean) proves the dimension equality by rewriting the set of functions being measured. The [full Serre duality theorem](TropicalRR/Phase06/Duality.lean) constructs the perfect pairing by multiplication followed by trace. The [theorem guide](THEOREMS.md) links both rank proofs, examples and the two proofs of gluing.

## Scope and credit

The formalization uses min-plus arithmetic. It includes the comparison with finite graphs and concrete results on stars and open sets. The global criterion uses one regular neighborhood star per point. General sheaf cohomology, a compact-support identification and a long exact sequence lie outside its scope.

The mathematics follows Matthew Baker’s *Revisiting the tropical Riemann–Roch theorem*. Baker used OpenAI’s Codex to write the Lean proofs, with ChatGPT assisting in planning and reviewing the formalization.

## Citation

If you use this formalization, please cite both Matthew Baker’s
*Revisiting the tropical Riemann–Roch theorem* and the [Lean formalization](CITATION.cff).
Please identify the release or commit you used.

## License

The code and original documentation in this repository are licensed under the
[Apache License, Version 2.0](LICENSE). The license does not cover the
accompanying paper. External dependencies retain their own licenses.
