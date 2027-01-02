# TDA Frontier

This Lake package provides a workspace for Lean modules that import both TDA and
cslib-frontier. It uses the repository's Lean and mathlib versions.

After running `scripts/bootstrap.sh` from the repository root, run these commands from
this directory to fetch the pinned mathlib cache and check the package:

```sh
../scripts/lean.sh lake exe cache get
../scripts/check.sh --frontier
```

The check fails before compilation if the mathlib cache is incomplete. It runs the
package build, hole and custom-axiom guards, live pin audit, theorem coverage check, the
statement-only Comparator contract in `comparator-statements.json` and the check of its closure
record `scripts/comparator/closure-record.tsv` through the repository's guarded Lean wrapper and
build exclusion. The record lists the TDA and TDAFrontier declarations that each target's
statement reaches. mathlib and cslib declarations are not recorded; `lake-manifest.json` pins
their revisions, and `lean-toolchain` pins the Lean toolchain.

Comparator's sandbox hides `/home`, `/root`, `/run`, `/tmp` and `/var` in at least one of its
steps, and this package needs the repository root at `..` to stay visible inside it. The checkout
must therefore lie outside these directories. From a checkout inside them, `scripts/check.sh
--frontier` and `scripts/check-comparator.sh --frontier` stop with exit 2 before they build
anything. Such a
checkout can be bind-mounted at a visible path and checked from there, for example:

```sh
sudo mkdir -p /mnt/tda-lib
sudo mount --bind <checkout> /mnt/tda-lib
```

The eight headline results in `TDA.Reeb.Complexity`, the four in
`TDA.Persistence.InterleavingComplexity` and the six in `TDA.Simplicial.Localization` are
statement-only Comparator targets; the one other headline result is exempt in
`scripts/comparator/exemptions.json` as not yet authored.

The Frontier build writes its dependencies and outputs under `.lake/` in this directory
and may also populate the root `.lake/build/` for its local TDA dependency.

The root Lake package builds TDA independently. Dependency licences are listed in
[NOTICE](../NOTICE).

## Headline results

<!-- headline-results:begin -->
- `TDA.Simplicial.Localization.unit_hard`
- `TDA.Persistence.Morse.Optimal.morse_hard`
- `TDA.Persistence.InterleavingComplexity.one_mem_NP`
- `TDA.Reeb.Complexity.gi_to_reeb`
- `TDA.Reeb.Complexity.reeb_to_gi`
- `TDA.Persistence.InterleavingComplexity.one_npComplete`
- `TDA.Persistence.InterleavingComplexity.distancePromise_npHard`
- `TDA.Persistence.InterleavingComplexity.estimator_implies_P_eq_NP`
- `TDA.Reeb.Complexity.reeb_mem_NP`
- `TDA.Reeb.Complexity.merge_mem_NP`
- `TDA.Reeb.Complexity.reeb_fourHeightUnitRadius_npHard`
- `TDA.Reeb.Complexity.merge_fourHeightUnitRadius_npHard`
- `TDA.Reeb.Complexity.reeb_npComplete`
- `TDA.Reeb.Complexity.merge_npComplete`
- `TDA.Simplicial.Localization.unit_poly`
- `TDA.Simplicial.Localization.residual_gap_hard`
- `TDA.Simplicial.Localization.cycle_gap_hard`
- `TDA.Simplicial.Localization.approx_implies_P_eq_NP`
- `TDA.Simplicial.Localization.emitter_implies_P_eq_NP`
<!-- headline-results:end -->
