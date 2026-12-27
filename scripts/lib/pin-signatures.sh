# shellcheck shell=bash
# Signature dumps (scripts/dump_pin_signatures.lean) of this checkout and of another commit, for
# scripts/check-released-signatures.sh and scripts/check-pin-types.sh. ROOT names the checkout.

# signatures_of_checkout <absolute out.tsv>: the checkout must already be built.
signatures_of_checkout() {
  TDA_SIGNATURE_OUT="$1" "$ROOT/scripts/lean.sh" lake env lean "$ROOT/scripts/dump_pin_signatures.lean" >&2
}

# signatures_of_commit <ref> <worktree> <absolute out.tsv>: build <ref> in the new detached worktree
# <worktree>, which the caller removes, with artifacts from the shared Lake cache, and dump it.
# When both trees pin the same dependencies, the worktree links to this checkout's packages
# instead of fetching its own; the resource locks cover the link's target.
signatures_of_commit() {
  local ref="$1" wt="$2" out="$3" file same=1
  git worktree add --detach "$wt" "$ref" >/dev/null || return 1
  for file in lean-toolchain lake-manifest.json; do
    cmp -s "$ROOT/$file" "$wt/$file" || same=0
  done
  (
    set -e
    cd "$wt"
    # The worktree's own git-local variables must not redirect lake's package clones.
    # shellcheck disable=SC2046
    unset $(git rev-parse --local-env-vars)
    if [ "$same" = 1 ] && [ -d "$ROOT/.lake/packages" ]; then
      mkdir -p .lake
      ln -s "$(cd "$ROOT/.lake/packages" && pwd -P)" .lake/packages
    else
      bash scripts/bootstrap.sh >&2
    fi
    ./scripts/lean.sh lake build >&2
    TDA_SIGNATURE_OUT="$out" ./scripts/lean.sh lake env lean "$ROOT/scripts/dump_pin_signatures.lean" >&2
  )
}
