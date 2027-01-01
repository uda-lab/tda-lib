#!/usr/bin/env bash
# Exit 2 unless Lake's Comparator sandbox shows the repository root, which frontier/ requires at
# `..` (frontier/lakefile.toml). The sandbox binds `/` read-only, hides /home, /root, /run, /tmp
# and /var in at least one of its steps, and binds back frontier/ but not its parent. This probe
# repeats that mount sequence; scripts/check.sh --frontier runs it before any cache or build work,
# and scripts/check-comparator.sh --frontier before its own builds. No option skips it.
set -uo pipefail

[ "$#" -eq 0 ] || { echo "usage: scripts/lib/frontier-visibility.sh" >&2; exit 64; }
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd -P)" || {
  echo "ERROR: could not resolve the checkout directory." >&2
  exit 2
}
if ! command -v bwrap >/dev/null 2>&1; then
  echo "ERROR: bubblewrap (bwrap) is unavailable; refusing to run Comparator without its sandbox." >&2
  exit 2
fi
if ! output="$(bwrap --unshare-all --ro-bind / / \
  --tmpfs /home --tmpfs /root --tmpfs /run/user --tmpfs /tmp \
  --proc /proc --dev /dev --tmpfs /run --tmpfs /var \
  --ro-bind "$root/frontier" "$root/frontier" \
  --die-with-parent --new-session \
  -- /bin/sh -c 'test -r "$1/lakefile.toml" && test -r "$1/lake-manifest.json"' sh "$root" 2>&1)"; then
  printf 'ERROR: the Comparator sandbox cannot see the TDA package at %s, which frontier/ requires at `..`.\n' "$root" >&2
  printf '%s\n' \
    "Lake's Comparator sandbox hides /home, /root, /run, /tmp and /var, so the checkout must lie" \
    "outside them. Place the checkout elsewhere, or bind-mount it at a visible path and run the" \
    "check from there, for example:" \
    "  sudo mkdir -p /mnt/tda-lib" >&2
  printf '  sudo mount --bind %q /mnt/tda-lib\n' "$root" >&2
  [ -z "$output" ] || printf '%s\n' "$output" >&2
  exit 2
fi
