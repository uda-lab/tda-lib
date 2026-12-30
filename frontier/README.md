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
package build, hole and custom-axiom guards, live pin audit, and theorem coverage check
through the repository's guarded Lean wrapper and build exclusion.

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
