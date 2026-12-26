#!/usr/bin/env bash
# Fail unless each library's root and area modules are pure aggregators: `import` lines, one module each (and
# the optional `module` header), comments and blank lines only. Theorems, definitions, namespaces,
# options and any other command belong in the individual modules the root imports; content in
# the root cannot be imported by a sibling module without an import cycle.
#
# Also fail when a module under a root's directory imports an area aggregator, other than the
# root's `Library` entry module (<root>/Library.lean): a module imports the modules it uses.
# An area aggregator gains a line whenever a module joins the area, and Lake would then rebuild
# every module importing it.
#
# The roots are read at run time from lakefile.toml with a real TOML parser (python3 tomllib):
# every `[[lean_lib]]` contributes its `roots` (default: its `name`), located under the package
# and library `srcDir`. The guard therefore follows scripts/rename-project.sh without a
# hard-coded library name. A missing lakefile.toml, parser or root file fails closed. Comments and
# strings are handled by the shared lexer scripts/lean-code-scan.awk (mode=root); no marker
# exempts a line.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != "--frontier" ]; }; then
  echo "usage: scripts/check-root-aggregator.sh [--frontier]" >&2
  exit 64
fi
PROJECT_ROOT="$ROOT"
if [ "${1:-}" = "--frontier" ]; then
  PROJECT_ROOT="$ROOT/frontier"
fi
cd "$PROJECT_ROOT"

# Prints one `<lib><TAB><root file><TAB><root module>` line per library root; exits non-zero on
# any problem.
roots="$(python3 - <<'PY'
import os, sys
try:
    import tomllib
except ImportError:
    sys.exit("ERROR: python3 >= 3.11 (tomllib) is required to read lakefile.toml.")
try:
    with open("lakefile.toml", "rb") as f:
        cfg = tomllib.load(f)
except (OSError, tomllib.TOMLDecodeError) as e:
    sys.exit(f"ERROR: cannot read lakefile.toml: {e}")
libs = cfg.get("lean_lib", [])
if not isinstance(libs, list) or not libs:
    sys.exit("ERROR: no [[lean_lib]] found in lakefile.toml.")
pkg_src = cfg.get("srcDir", ".")
for lib in libs:
    name = lib.get("name")
    roots = lib.get("roots", [name])
    if not isinstance(name, str) or not name or not isinstance(roots, list) \
            or not roots or not all(isinstance(r, str) and r for r in roots):
        sys.exit(f"ERROR: [[lean_lib]] entry without a usable name/roots: {lib!r}")
    for r in roots:
        path = os.path.normpath(os.path.join(pkg_src, lib.get("srcDir", "."),
                                             *r.split("."))) + ".lean"
        print(f"{name}\t{path}\t{r}")
PY
)"

status=0
check_aggregator() {
  local lib="$1" f="$2" kind="$3"
  if [ ! -f "$f" ]; then
    echo "ERROR: $kind module $f of lean_lib '$lib' not found." >&2
    status=1
    return
  fi
  # The lexer splits multibyte characters byte-wise; BSD/macOS awk aborts on the fragments in a UTF-8 locale, so run it in C.
  violations="$(LC_ALL=C awk -v mode=root -f "$ROOT/scripts/lean-code-scan.awk" "$f")"
  if [ -n "$violations" ]; then
    printf '%s\n' "$violations" >&2
    echo "ERROR: $f is the $kind aggregator: one 'import <Module>' per line, comments and blank lines only. Move the lines above into a module of lean_lib '$lib' and import it here." >&2
    status=1
  else
    echo "OK: $f is imports-only."
  fi
}
# check_area_imports <area root> <area module>...: no module under <area root> except
# <area root>/Library.lean imports one of the area modules; prints `file:line: import <module>`.
check_area_imports() {
  local area_root="$1" offenders
  shift
  [ "$#" -gt 0 ] || return 0
  offenders="$(find "$area_root" -type f -name '*.lean' ! -path "$area_root/Library.lean" -print0 \
    | sort -z \
    | LC_ALL=C xargs -0 -r awk -v mode=import-lines \
        -f "$ROOT/scripts/lean-code-scan.awk" \
    | LC_ALL=C awk -v areas="$*" '
        BEGIN { n = split(areas, a, " "); for (i = 1; i <= n; i++) area[a[i]] = 1 }
        match($0, /:[0-9]+:/) {
          module = substr($0, RSTART + RLENGTH)
          if (module in area)
            printf "%s: import %s\n", substr($0, 1, RSTART + RLENGTH - 2), module
        }')"
  if [ -n "$offenders" ]; then
    printf '%s\n' "$offenders" >&2
    echo "ERROR: the modules above import an area aggregator of $area_root; import the modules they use instead. Only the root and $area_root/Library.lean may import an area aggregator." >&2
    status=1
  else
    echo "OK: no module under $area_root/ other than Library.lean imports an area aggregator."
  fi
}
while IFS=$'\t' read -r lib f root_module; do
  check_aggregator "$lib" "$f" root
  # Each immediate source area owns an imports-only sibling to its directory.
  area_root="${f%.lean}"
  if [ -d "$area_root" ]; then
    area_modules=()
    while IFS= read -r -d '' area; do
      check_aggregator "$lib" "$area_root/$(basename "$area").lean" area
      area_modules+=("$root_module.$(basename "$area")")
    done < <(find "$area_root" -mindepth 1 -maxdepth 1 -type d -print0 | sort -z)
    # bash 3.2 treats the expansion of an empty array as unbound under `set -u`.
    check_area_imports "$area_root" ${area_modules[@]+"${area_modules[@]}"}
  fi
done <<< "$roots"

# The Frontier package has two declared area aggregators that do not yet have source
# directories. Check them explicitly: a flat module such as TDA.Basic.lean is not, by itself,
# evidence that it is an area aggregator.
if [ "${1:-}" = "--frontier" ]; then
  for area in Persistence Reeb; do
    check_aggregator TDAFrontier "TDAFrontier/$area.lean" area
  done
fi
exit "$status"
