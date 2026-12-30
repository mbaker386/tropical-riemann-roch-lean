# Verification

From the directory containing [lakefile.lean](lakefile.lean), run `bash scripts/verify.sh`. The [script](scripts/verify.sh) stops on a failed command.

## Environment

Use Git, Bash, Lean 4.35.0 and Lake. The [toolchain](lean-toolchain) selects Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The [manifest](lake-manifest.json) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679` and records its transitive dependencies. Keep the manifest in place. On a fresh checkout with Elan installed, `lake exe cache get` fetches the matching Mathlib cache. Initial setup requires access to the toolchain, dependencies and cache servers.

## What the command checks

1. `lake build` builds the default library. The script checks for the compiled [root module](TropicalRR.lean). To request that target explicitly, use `lake build TropicalRR`.
2. `lake env lean test/Smoke.lean` compiles the [example](test/Smoke.lean) in the [README](README.md) through a single import. It proves the equality of dimensions and prints the types of the key theorems.
3. `lake env lean test/Applications.lean` checks [21 applications](test/Applications.lean) against explicitly written propositions and prints the axioms they use. These include the Euler characteristic, both rank proofs and both proofs of gluing.
4. `lake env lean test/Axioms.lean` checks the [imported library](test/Axioms.lean) by defining module, including generated declarations. It rejects unsafe project declarations and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`.

The checks rely on the Lean kernel, the standard library, the pinned dependencies and the local build environment. They check elaboration and axiom use. They do not compare proof terms across versions, enforce particular proof routes or establish that a statement captures its intended mathematical meaning. Use the [theorem guide](THEOREMS.md) to inspect the statements and proofs.
