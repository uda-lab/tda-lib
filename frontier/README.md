# TDA Frontier

This Lake package provides a workspace for Lean modules that import both TDA and
cslib-frontier. It uses the repository's Lean and mathlib versions.

Run from this directory to fetch the pinned mathlib cache and build the default target.

```sh
../scripts/lean.sh lake exe cache get
../scripts/lean.sh lake build
```

A frontier build writes its dependencies and outputs under `.lake/` in this directory and may
also populate the root `.lake/build/` for its local TDA dependency.

The root Lake package builds TDA independently. Dependency licences are listed in
[NOTICE](../NOTICE).
