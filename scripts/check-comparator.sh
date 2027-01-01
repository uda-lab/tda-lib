#!/usr/bin/env bash
# Fail-closed Comparator wrapper for both root contracts, or with `--frontier` for the Frontier
# package's statement-only contract (frontier/comparator-statements.json, run from frontier/).
# Their solution modules are imports-only aggregators so each contract can list targets from
# several modules.
# Called standalone and by scripts/check.sh after its coverage step (inside the same build lock);
# the gate then reads the coverage inputs, this contract included, again. That coverage step
# (scripts/lib/comparator-coverage-body.lean) requires every contract target to be a listed
# headline result of docs/api.md (frontier/README.md for `--frontier`).
#
# The reference contract (comparator.json, root only) checks agreement between the production
# solution and the already-reviewed ComparatorChallenge reference. Each statement-only contract
# (comparator-statements.json at the root; frontier/comparator-statements.json with `--frontier`,
# the only contract that run checks) checks that the theorems of its Solution tree, proved from the
# production library, state exactly its Challenge statements and use only the permitted axioms.
# Neither establishes fidelity to a source digest under docs/math/
# (docs/adr/0003-comparator-pilot-contract.md).
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"
unset TDA_SORRY_AUDIT_SCOPE_FILE

die() {
  printf 'ERROR: %s\n' "$1" >&2
  exit 2
}

# scripts/print_axioms/*.lean pins several thousand theorems in this repository: the pinned
# inventory is passed to jq through a file (--slurpfile), never as a command-line argument
# (--argjson), to stay well under ARG_MAX.
pinned_targets_file="$(mktemp)" || die "could not create a temporary file for the pinned theorem inventory."
audit_dir="$(mktemp -d)" || die "could not create a temporary directory for the all-declarations audit."
trap 'rm -f "$pinned_targets_file"; rm -rf "$audit_dir"' EXIT

# `--frontier` selects the package; it is not an override of anything the run does.
package=root
if [ "$#" -eq 1 ] && [ "$1" = --frontier ]; then package=frontier; shift; fi
[ "$#" -eq 0 ] || die "this wrapper accepts no command-line overrides; refusing sandbox bypass and externally supplied exports."

# PROJECT is the Lake project Comparator runs in; PREFIX is its path relative to ROOT in messages.
if [ "$package" = frontier ]; then
  PROJECT="$ROOT/frontier"
  PREFIX="frontier/"
  STATEMENT_LIBRARY=FrontierComparatorStatements
  CONFIG=""
else
  PROJECT="$ROOT"
  PREFIX=""
  STATEMENT_LIBRARY=ComparatorStatements
  CONFIG="$ROOT/comparator.json"
fi
STATEMENT_CONFIG="$PROJECT/comparator-statements.json"
STATEMENT_DIR="$PROJECT/$STATEMENT_LIBRARY"
PINS="$PROJECT/scripts/print_axioms"

# Comparator resolves dependencies inside its bubblewrap sandbox and cannot write a missing
# manifest back into the project. It also needs the repository's selected Lean toolchain.
[ -s "$PROJECT/lean-toolchain" ] || die "${PREFIX}lean-toolchain is missing or empty."
[ -s "$PROJECT/lake-manifest.json" ] || die "${PREFIX}lake-manifest.json is missing or empty; run the existing pinned build first."
[ -d "$PINS" ] || die "${PREFIX}scripts/print_axioms/ is missing or unreadable."
if [ "$package" = root ]; then
  [ -s "$CONFIG" ] || die "comparator.json is missing or empty."
fi
[ -s "$STATEMENT_CONFIG" ] || die "${PREFIX}comparator-statements.json is missing or empty."
command -v jq >/dev/null 2>&1 || die "jq is required to validate the Comparator config."
command -v awk >/dev/null 2>&1 || die "awk is required to verify the production/reference import boundary."
command -v find >/dev/null 2>&1 || die "find is required to enumerate project Lean modules."
command -v xargs >/dev/null 2>&1 || die "xargs is required to read pinned theorem names from scripts/print_axioms/*.lean."
command -v python3 >/dev/null 2>&1 || die "python3 (with the standard tomllib module) is required to reject a configured srcDir."
[ -x "$ROOT/scripts/lean.sh" ] || die "scripts/lean.sh is missing or not executable."
command -v lake >/dev/null 2>&1 || die "lake is unavailable; install/use the repository's pinned Lean toolchain."

# Keep the Comparator target inventory aligned with the current pinned-theorem inventory
# rather than maintaining a second target list in this wrapper. comparator.json's
# theorem_names must be a duplicate-free, non-empty, pinned SUBSET of that inventory, not
# equal to it: a reference exists for each target, not for every public theorem the
# repository has pinned across scripts/print_axioms/*.lean.
if ! find "$PINS" -maxdepth 1 -type f -name '*.lean' -print0 \
    | xargs -0 sed -nE 's/^[[:space:]]*#print[[:space:]]+axioms[[:space:]]+([^[:space:]]+).*$/\1/p' \
    | jq -R . | jq -s 'unique' > "$pinned_targets_file"; then
  die "could not read pinned theorem names from ${PREFIX}scripts/print_axioms/*.lean."
fi

# Statement-only targets are aliases whose production suffixes are pinned public theorems.
if ! jq -e --slurpfile pinned_targets_wrapped "$pinned_targets_file" \
    --arg library "$STATEMENT_LIBRARY" '
  ($pinned_targets_wrapped[0]) as $pinned_targets |
  type == "object" and
  (keys | sort) == ["challenge_module", "definition_names", "permitted_axioms", "solution_module", "theorem_names"] and
  .challenge_module == ($library + ".Challenge") and
  .solution_module == ($library + ".Solution") and
  (.theorem_names | type) == "array" and
  (.theorem_names | length) > 0 and
  (.theorem_names | all(type == "string" and startswith("ComparatorStatement.TDA."))) and
  (.theorem_names | unique | length) == (.theorem_names | length) and
  ([.theorem_names[] | sub("^ComparatorStatement\\."; "")] | unique | length) == (.theorem_names | length) and
  ([.theorem_names[] | sub("^ComparatorStatement\\."; "")] - $pinned_targets) == [] and
  .definition_names == [] and
  .permitted_axioms == ["propext", "Classical.choice", "Quot.sound"]
' "$STATEMENT_CONFIG" >/dev/null 2>&1; then
  die "${PREFIX}comparator-statements.json is malformed, has a target that is not pinned, or differs from the statement-only contract shape or exact axiom allowlist."
fi
[ "$(cat "$pinned_targets_file")" != "[]" ] || die "${PREFIX}scripts/print_axioms/*.lean has no pinned theorem targets."

# These fields are part of the reviewed contract shape (Issue #855). An unexpected field, a
# theorem_names entry outside the pinned inventory, a duplicate or empty theorem_names, an
# added definition hole, or an axiom expansion is a configuration error, not a request to
# proceed. The pinned inventory (several thousand entries) is read via --slurpfile, not
# --argjson: passing it as a command-line argument would exceed ARG_MAX.
if [ "$package" = root ] && ! jq -e --slurpfile pinned_targets_wrapped "$pinned_targets_file" '
  ($pinned_targets_wrapped[0]) as $pinned_targets |
  type == "object" and
  (keys | sort) == ["challenge_module", "definition_names", "permitted_axioms", "solution_module", "theorem_names"] and
  .challenge_module == "ComparatorChallenge.Reference" and
  .solution_module == "TDA.Library" and
  (.theorem_names | type) == "array" and
  (.theorem_names | length) > 0 and
  (.theorem_names | all(type == "string")) and
  (.theorem_names | unique | length) == (.theorem_names | length) and
  (.theorem_names - $pinned_targets) == [] and
  .definition_names == [] and
  .permitted_axioms == ["propext", "Classical.choice", "Quot.sound"]
' "$CONFIG" >/dev/null 2>&1; then
  die "comparator.json is malformed or differs from the reviewed contract shape, pinned targets, or exact axiom allowlist."
fi

# Keep the independently authored challenge and the production library on separate import
# boundaries in both directions. The production boundary is every project Lean source outside
# ComparatorChallenge (the same scope scripts/check-no-sorry.sh and
# scripts/check-no-custom-axiom.sh already use), not just comparator.json's solution_module:
# the contract names its targets, but the import-boundary guarantee covers the whole
# production tree. Challenge sources may import other challenge modules or package
# dependencies, but not any project-local module: that rule closes transitive bridges through
# auxiliary source files as well as direct imports.
if [ "$package" = root ]; then
  solution_module="$(jq -r '.solution_module' "$CONFIG")"
  # `${var//.//}`, not `${var//./\/}`: bash 3.2 (macOS /bin/bash) keeps the backslash in the latter.
  solution_path="$ROOT/${solution_module//.//}.lean"
  [ -f "$solution_path" ] || die "the solution module $solution_module has no corresponding Lean source: $solution_path"
  case "$solution_path/" in
    "$ROOT/TDA/"*) ;;
    *) die "the solution module $solution_module is outside the production library TDA." ;;
  esac
fi
[ -f "$ROOT/TDA.lean" ] && [ -d "$ROOT/TDA" ] \
  || die "the production TDA library root is missing or unreadable."
if [ "$package" = root ]; then
  [ -f "$ROOT/ComparatorChallenge.lean" ] && [ -d "$ROOT/ComparatorChallenge" ] \
    || die "the ComparatorChallenge library root is missing or unreadable."
else
  [ -f "$PROJECT/TDAFrontier.lean" ] && [ -d "$PROJECT/TDAFrontier" ] \
    || die "the production TDAFrontier library root is missing or unreadable."
fi
[ -f "$STATEMENT_DIR/Challenge.lean" ] \
  && [ -f "$STATEMENT_DIR/Solution.lean" ] \
  && [ -d "$STATEMENT_DIR/Challenge" ] \
  && [ -d "$STATEMENT_DIR/Solution" ] \
  || die "the $STATEMENT_LIBRARY Challenge and Solution roots are missing or unreadable."
[ ! -L "$ROOT/TDA.lean" ] && [ ! -L "$ROOT/TDA" ] \
  || die "the production TDA roots must not be symlinks."
if [ "$package" = root ]; then
  [ ! -L "$ROOT/ComparatorChallenge.lean" ] && [ ! -L "$ROOT/ComparatorChallenge" ] \
    || die "the ComparatorChallenge roots must not be symlinks."
else
  [ ! -L "$PROJECT" ] && [ ! -L "$PROJECT/TDAFrontier.lean" ] && [ ! -L "$PROJECT/TDAFrontier" ] \
    || die "the production TDAFrontier roots must not be symlinks."
fi
{ [ "$package" = root ] || [ ! -L "$STATEMENT_DIR" ]; } \
  && [ ! -L "$STATEMENT_DIR/Challenge.lean" ] \
  && [ ! -L "$STATEMENT_DIR/Solution.lean" ] \
  && [ ! -L "$STATEMENT_DIR/Challenge" ] \
  && [ ! -L "$STATEMENT_DIR/Solution" ] \
  || die "the $STATEMENT_LIBRARY roots must not be symlinks."
# Fail closed on any configured srcDir, in any spelling, for either lean_lib. Every
# project_module_name computed below is a direct repo-root-relative path -> dotted-name
# conversion (slashes to dots), which is only correct when every Lean target uses Lake's
# default srcDir (".", i.e. no override): a non-default srcDir keeps the source directory in
# the file path but not in the real Lean import name, so a bridge module placed under it
# could import production while this wrapper's name mapping never recognises the match,
# letting ComparatorChallenge import that bridge undetected. TOML's string/key grammar has no
# bound on how a key's raw text can differ from its decoded value (escapes, literal-string
# quoting, line-continuation, a basic-string key with a Unicode escape whose raw bytes contain
# no literal `srcDir`, etc.), so matching the textual pattern `srcDir` can never close this
# class for good — only decoding every key the way Lake's own TOML parser does can
# (precedent: generalized-jetedmd PR #277, where three successive codex reviews defeated
# successive text-matching attempts). Decode lakefile.toml with Python's standard `tomllib`
# and recursively check every *decoded* key, at every nesting level (top-level tables,
# `[[lean_lib]]` array entries, inline tables), for the literal decoded key name `srcDir`. A
# `lakefile.lean` could set srcDir programmatically where no TOML scan would see it; this
# wrapper supports TOML configuration only, so reject outright if one exists.
# With `--frontier` both the Frontier package and its TDA dependency (the root package) are
# checked, since the statement library imports modules of both.
lake_config_dirs=("$ROOT")
[ "$package" = root ] || lake_config_dirs+=("$PROJECT")
for lake_config_dir in "${lake_config_dirs[@]}"; do
  lake_config_label="${lake_config_dir#"$ROOT"}"
  lake_config_label="${lake_config_label#/}"
  lake_config_label="${lake_config_label:+$lake_config_label/}"
  [ ! -f "$lake_config_dir/lakefile.lean" ] \
    || die "${lake_config_label}lakefile.lean exists; this wrapper only supports lakefile.toml and cannot scan a Lean build config for a programmatic srcDir override."
  # No `set -e` is active in this script, so this assignment does not abort on a nonzero exit
  # and `$?` right after it still reflects python3's own exit status.
  srcdir_check_output="$(python3 -I -B -c '
import sys, tomllib

def has_src_dir(node):
    if isinstance(node, dict):
        return "srcDir" in node or any(has_src_dir(v) for v in node.values())
    if isinstance(node, list):
        return any(has_src_dir(v) for v in node)
    return False

try:
    with open(sys.argv[1], "rb") as f:
        doc = tomllib.load(f)
except Exception as e:
    print(f"could not parse lakefile.toml as TOML: {e}", file=sys.stderr)
    sys.exit(2)

sys.exit(1 if has_src_dir(doc) else 0)
  ' "$lake_config_dir/lakefile.toml" 2>&1)"
  srcdir_check_status=$?
  if [ "$srcdir_check_status" -eq 1 ]; then
    die "${lake_config_label}lakefile.toml configures a srcDir (found by decoding the TOML document, not by text matching); this wrapper's module-name mapping assumes every target uses Lake's default srcDir. Derive module names from Lake's configured source roots before adding a srcDir, or remove the srcDir override."
  elif [ "$srcdir_check_status" -ne 0 ]; then
    die "could not check ${lake_config_label}lakefile.toml for a configured srcDir: $srcdir_check_output"
  fi
done

# Ignore repository metadata, local build output, agent worktrees and agent scratch space —
# the same exclusions scripts/check-no-sorry.sh and scripts/check-no-custom-axiom.sh use — plus
# .claude/skills, whose entries are this repository's own compatibility symlinks into
# .agents/skills (documentation only, never Lean sources); excluding it here does not weaken
# the check below, which only ever flags a symlinked *.lean file or symlinked directory in the
# first place. A symlinked source file or directory elsewhere could otherwise hide an import
# from the enumeration below.
if ! project_symlinks="$(find "$ROOT" \
  \( -name '.git' -o -name '.lake' -o -path "$ROOT/.agents/worktrees" -o -path "$ROOT/.agents/scratch" \
     -o -path "$ROOT/.claude/worktrees" -o -path "$ROOT/.claude/scratch" -o -path "$ROOT/.claude/skills" \) -prune \
  -o -type l -print 2>&1)"; then
  die "could not check project Lean sources for symlinks: $project_symlinks"
fi
while IFS= read -r link; do
  [ -n "$link" ] || continue
  if [[ "$link" == *.lean ]] || [ -d "$link" ]; then
    if [[ "$link" == "$ROOT/build/"* ]]; then
      die "project Lean sources must not be hidden behind symlinks: $link (this path is under ignored build output; remove the directory, e.g. rm -rf \"$ROOT/build\", and keep any Python virtual environment, such as the docsite one, outside the checkout)"
    fi
    die "project Lean sources must not be hidden behind symlinks: $link"
  fi
done <<< "$project_symlinks"

if ! project_sources="$(find "$ROOT" \
  \( -name '.git' -o -name '.lake' -o -path "$ROOT/.agents/worktrees" -o -path "$ROOT/.agents/scratch" \
     -o -path "$ROOT/.claude/worktrees" -o -path "$ROOT/.claude/scratch" -o -path "$ROOT/.claude/skills" \) -prune \
  -o -type f -name '*.lean' -print 2>&1)"; then
  die "could not enumerate project Lean modules: $project_sources"
fi
[ -n "$project_sources" ] || die "the project has no Lean source files."
production_source_count=0
challenge_source_count=0
while IFS= read -r source; do
  [ -n "$source" ] || continue
  case "$source" in
    "$ROOT/ComparatorChallenge.lean"|"$ROOT/ComparatorChallenge/"*)
      forbidden_target=TDA
      challenge_source_count=$((challenge_source_count + 1))
      boundary_description="ComparatorChallenge modules must not import TDA"
      ;;
    *)
      forbidden_target=ComparatorChallenge
      production_source_count=$((production_source_count + 1))
      boundary_description="project production and auxiliary modules must not import ComparatorChallenge"
      ;;
  esac
  if ! boundary_output="$(LC_ALL=C awk -v mode=import -v import_target="$forbidden_target" \
    -f "$ROOT/scripts/lean-code-scan.awk" "$source")"; then
    die "could not inspect import boundary in $source."
  fi
  [ -z "$boundary_output" ] || die "$boundary_description: $boundary_output"
done <<< "$project_sources"
[ "$production_source_count" -gt 0 ] \
  || die "the production project has no Lean source files to boundary-check."
# Only the root reference contract needs ComparatorChallenge; with --frontier its imports are
# checked whenever its sources are present.
[ "$challenge_source_count" -gt 0 ] || [ "$package" = frontier ] \
  || die "the ComparatorChallenge library has no Lean source files to boundary-check."

# A challenge could otherwise import a local helper that imports TDA, even though neither
# edge directly crosses the library boundary. Treat every project source outside
# ComparatorChallenge as a forbidden local dependency of challenge modules.
# index_project_modules <package directory>: name every project source as a module of the Lake
# package in that directory (the checkout root, or frontier/, whose own sources drop the prefix).
declare -a project_module_names=()
declare -a project_module_sources=()
index_project_modules() {
  local package_prefix="${1#"$ROOT"}" source relative_source module_name
  package_prefix="${package_prefix#/}"
  project_module_names=()
  project_module_sources=()
  while IFS= read -r source; do
    [ -n "$source" ] || continue
    relative_source="${source#"$ROOT"/}"
    [[ "$relative_source" != *[[:space:]]* ]] \
      || die "project Lean module paths with whitespace cannot be checked safely: $source"
    module_name="${relative_source%.lean}"
    if [ -n "$package_prefix" ]; then
      case "$module_name" in "$package_prefix"/*) module_name="${module_name#"$package_prefix"/}" ;; esac
    fi
    module_name="${module_name//\//.}"
    if [ -n "$module_name" ]; then
      project_module_names+=("$module_name")
      project_module_sources+=("$source")
    fi
  done <<< "$project_sources"
}
# check_statement_boundary <library> <library directory> <outside description>
#   <allowed description> <production path stem>...: sources outside the library and outside
# ComparatorChallenge must not import it; its Challenge and Solution subtrees must not import
# each other, and may import, among project sources, only their own subtree and the production
# sources below the given stems (`<stem>.lean`, `<stem>/`).
check_statement_boundary() {
  local library="$1" library_dir="$2" outside_description="$3" allowed_description="$4"
  shift 4
  local source statement_side imported_modules imported_module index candidate_source stem allowed
  while IFS= read -r source; do
    [ -n "$source" ] || continue
    case "$source" in
      "$library_dir/Challenge.lean"|"$library_dir/Challenge/"*)
        statement_side=Challenge ;;
      "$library_dir/Solution.lean"|"$library_dir/Solution/"*)
        statement_side=Solution ;;
      "$ROOT/ComparatorChallenge.lean"|"$ROOT/ComparatorChallenge/"*)
        continue ;;
      *)
        statement_side=Production ;;
    esac
    if ! imported_modules="$(LC_ALL=C awk -v mode=imports -f "$ROOT/scripts/lean-code-scan.awk" "$source")"; then
      die "could not enumerate imports in $source."
    fi
    while IFS= read -r imported_module; do
      [ -n "$imported_module" ] || continue
      case "$statement_side" in
        Production)
          case "$imported_module" in
            "$library"|"$library".*)
              die "$outside_description must not import $library: $source imports $imported_module" ;;
          esac ;;
        Challenge|Solution)
          case "$statement_side:$imported_module" in
            Challenge:"$library".Solution|Challenge:"$library".Solution.*)
              die "$library subtrees must not import each other: $source imports $imported_module" ;;
            Solution:"$library".Challenge|Solution:"$library".Challenge.*)
              die "$library subtrees must not import each other: $source imports $imported_module" ;;
          esac
          for index in "${!project_module_names[@]}"; do
            [ "${project_module_names[$index]}" = "$imported_module" ] || continue
            candidate_source="${project_module_sources[$index]}"
            allowed=0
            for stem in "$@" "$library_dir/$statement_side"; do
              case "$candidate_source" in "$stem.lean"|"$stem/"*) allowed=1 ;; esac
            done
            [ "$allowed" = 1 ] && continue
            die "$library $statement_side may import only its own subtree and production $allowed_description modules: $source imports $imported_module from $candidate_source"
          done ;;
      esac
    done <<< "$imported_modules"
  done <<< "$project_sources"
}
# Root mode's rules hold in both modes, over module names of the root package.
index_project_modules "$ROOT"
check_statement_boundary ComparatorStatements "$ROOT/ComparatorStatements" \
  "production, Frontier and auxiliary modules" TDA "$ROOT/TDA"
while IFS= read -r source; do
  [ -n "$source" ] || continue
  case "$source" in
    "$ROOT/ComparatorChallenge.lean"|"$ROOT/ComparatorChallenge/"*) ;;
    *) continue ;;
  esac
  if ! imported_modules="$(LC_ALL=C awk -v mode=imports -f "$ROOT/scripts/lean-code-scan.awk" "$source")"; then
    die "could not enumerate imports in ComparatorChallenge source $source."
  fi
  while IFS= read -r imported_module; do
    [ -n "$imported_module" ] || continue
    for index in "${!project_module_names[@]}"; do
      [ "${project_module_names[$index]}" = "$imported_module" ] || continue
      candidate_source="${project_module_sources[$index]}"
      case "$candidate_source" in
        "$ROOT/ComparatorChallenge.lean"|"$ROOT/ComparatorChallenge/"*) continue ;;
      esac
      die "ComparatorChallenge modules must not import project-local modules outside ComparatorChallenge: $source imports $imported_module from $candidate_source"
    done
  done <<< "$imported_modules"
done <<< "$project_sources"
# With --frontier, the same statement-library rule holds for the Frontier statement library,
# over module names of the Frontier package, whose production libraries are TDA and TDAFrontier.
if [ "$package" = frontier ]; then
  index_project_modules "$PROJECT"
  check_statement_boundary "$STATEMENT_LIBRARY" "$STATEMENT_DIR" \
    "production, root statement-only and auxiliary modules" "TDA and TDAFrontier" \
    "$ROOT/TDA" "$PROJECT/TDAFrontier"
fi

# Check source-form holes after the import-boundary scan so decorated imports are rejected by
# the boundary that governs them, before the narrower challenge-source grammar is applied.
if [ "$package" = root ]; then
  python3 -I -B "$ROOT/scripts/lib/check-comparator-sorry.py" "$ROOT" \
    || die "Comparator challenge source-form sorry guard failed."
else
  python3 -I -B "$ROOT/scripts/lib/check-comparator-sorry.py" --frontier "$ROOT" \
    || die "FrontierComparatorStatements source-form sorry guard failed."
fi

# Audit every declaration in ComparatorChallenge itself. The shared Lean pass checks direct
# sorryAx uses and permits one only when comparator.json names that exact theorem and its whole
# proof value is `sorry`; ALLOW_SORRY markers still map to one declaration range as elsewhere.
if [ "$package" = root ]; then
  "$ROOT/scripts/lean.sh" lake build ComparatorChallenge \
    || die "could not build ComparatorChallenge for the all-declarations audit."
  comparator_targets_file="$audit_dir/comparator-targets.txt"
  comparator_modules_file="$audit_dir/comparator-source-modules.txt"
  sorry_markers_file="$audit_dir/sorry-markers.tsv"
  audit_script="$audit_dir/comparator-sorry-audit.lean"
  jq -r '.theorem_names[]' "$CONFIG" > "$comparator_targets_file" \
    || die "could not read Comparator theorem targets for the all-declarations audit."
  while IFS= read -r source; do
    [ -n "$source" ] || continue
    case "$source" in
      "$ROOT/ComparatorChallenge.lean"|"$ROOT/ComparatorChallenge/"*) ;;
      *) continue ;;
    esac
    relative_source="${source#"$ROOT"/}"
    module_name="${relative_source%.lean}"
    module_name="${module_name//\//.}"
    printf '%s\n' "$module_name" >> "$comparator_modules_file"
  done <<< "$project_sources"
  LC_ALL=C sort -u "$comparator_modules_file" -o "$comparator_modules_file" \
    || die "could not sort ComparatorChallenge source modules for the all-declarations audit."
  bash "$ROOT/scripts/lib/write-sorry-markers.sh" "$ROOT" ComparatorChallenge "$sorry_markers_file" \
    || die "could not map ALLOW_SORRY markers in ComparatorChallenge."
  {
    printf '%s\n' 'import ComparatorChallenge' 'import Lean.Util.CollectAxioms'
    cat "$ROOT/scripts/lib/all-declarations-sorry-audit.lean"
  } > "$audit_script" || die "could not create the Comparator all-declarations audit."
  if ! TDA_SORRY_AUDIT_LIBRARY=ComparatorChallenge \
    TDA_SORRY_AUDIT_MARKERS_FILE="$sorry_markers_file" \
    TDA_SORRY_AUDIT_COMPARATOR_TARGETS_FILE="$comparator_targets_file" \
    TDA_SORRY_AUDIT_EXPECTED_MODULES_FILE="$comparator_modules_file" \
    "$ROOT/scripts/lean.sh" lake env lean "$audit_script"; then
    die "ComparatorChallenge all-declarations sorryAx audit failed."
  fi
fi

if [ "$package" = root ]; then
  # The statement-only challenge has the same whole-proof sorry exception, but no declaration
  # outside its target theorem names. Its solution subtree is checked by the textual guard above.
  "$ROOT/scripts/lean.sh" lake build ComparatorStatements.Challenge ComparatorStatements.Solution \
    || die "could not build ComparatorStatements for the all-declarations audit."
  statement_targets_file="$audit_dir/comparator-statement-targets.txt"
  statement_modules_file="$audit_dir/comparator-statement-source-modules.txt"
  statement_markers_file="$audit_dir/comparator-statement-sorry-markers.tsv"
  statement_audit_script="$audit_dir/comparator-statement-sorry-audit.lean"
  jq -r '.theorem_names[]' "$STATEMENT_CONFIG" > "$statement_targets_file" \
    || die "could not read statement-only Comparator targets for the all-declarations audit."
  while IFS= read -r source; do
    [ -n "$source" ] || continue
    case "$source" in
      "$ROOT/ComparatorStatements/Challenge.lean"|"$ROOT/ComparatorStatements/Challenge/"*) ;;
      *) continue ;;
    esac
    relative_source="${source#"$ROOT"/}"
    module_name="${relative_source%.lean}"
    module_name="${module_name//\//.}"
    printf '%s\n' "$module_name" >> "$statement_modules_file"
  done <<< "$project_sources"
  LC_ALL=C sort -u "$statement_modules_file" -o "$statement_modules_file" \
    || die "could not sort statement-only source modules for the all-declarations audit."
  bash "$ROOT/scripts/lib/write-sorry-markers.sh" "$ROOT" ComparatorStatements/Challenge \
    "$statement_markers_file" \
    || die "could not map ALLOW_SORRY markers in ComparatorStatements/Challenge."
  {
    printf '%s\n' 'import ComparatorStatements.Challenge' 'import Lean.Util.CollectAxioms'
    cat "$ROOT/scripts/lib/all-declarations-sorry-audit.lean"
  } > "$statement_audit_script" || die "could not create the statement-only all-declarations audit."
  if ! TDA_SORRY_AUDIT_LIBRARY=ComparatorStatements.Challenge \
    TDA_SORRY_AUDIT_MARKERS_FILE="$statement_markers_file" \
    TDA_SORRY_AUDIT_COMPARATOR_TARGETS_FILE="$statement_targets_file" \
    TDA_SORRY_AUDIT_EXPECTED_MODULES_FILE="$statement_modules_file" \
    "$ROOT/scripts/lean.sh" lake env lean "$statement_audit_script"; then
    die "ComparatorStatements.Challenge all-declarations sorryAx audit failed."
  fi
else
  # Frontier: the challenge audit has the same whole-proof sorry exception; the solution audit
  # has none, so a proof that a compiled solution module replaced by sorryAx fails. Every source
  # module of each subtree must be loaded by its import. Lake runs from frontier/.
  # Before any build, Lake's sandbox must show the TDA package that frontier/ requires at `..`.
  bash "$ROOT/scripts/lib/frontier-visibility.sh" || exit 2
  (cd "$PROJECT" && "$ROOT/scripts/lean.sh" lake build \
      "$STATEMENT_LIBRARY.Challenge" "$STATEMENT_LIBRARY.Solution") \
    || die "could not build $STATEMENT_LIBRARY for the all-declarations audit."
  jq -r '.theorem_names[]' "$STATEMENT_CONFIG" > "$audit_dir/frontier-targets.txt" \
    || die "could not read statement-only Comparator targets for the all-declarations audit."
  for side in Challenge Solution; do
    side_modules="$audit_dir/frontier-$side-modules.txt"
    side_markers="$audit_dir/frontier-$side-markers.tsv"
    side_script="$audit_dir/frontier-$side-audit.lean"
    : > "$side_modules"
    while IFS= read -r source; do
      [ -n "$source" ] || continue
      case "$source" in
        "$STATEMENT_DIR/$side.lean"|"$STATEMENT_DIR/$side/"*) ;;
        *) continue ;;
      esac
      relative_source="${source#"$PROJECT"/}"
      module_name="${relative_source%.lean}"
      printf '%s\n' "${module_name//\//.}" >> "$side_modules"
    done <<< "$project_sources"
    LC_ALL=C sort -u "$side_modules" -o "$side_modules" \
      || die "could not sort $STATEMENT_LIBRARY.$side source modules for the all-declarations audit."
    if [ "$side" = Challenge ]; then
      bash "$ROOT/scripts/lib/write-sorry-markers.sh" "$PROJECT" "$STATEMENT_LIBRARY/Challenge" \
        "$side_markers" \
        || die "could not map ALLOW_SORRY markers in ${PREFIX}$STATEMENT_LIBRARY/Challenge."
    else
      : > "$side_markers"
    fi
    {
      printf '%s\n' "import $STATEMENT_LIBRARY.$side" 'import Lean.Util.CollectAxioms'
      cat "$ROOT/scripts/lib/all-declarations-sorry-audit.lean"
    } > "$side_script" || die "could not create the $STATEMENT_LIBRARY.$side all-declarations audit."
    if ! (
      cd "$PROJECT" || exit 1
      export TDA_SORRY_AUDIT_LIBRARY="$STATEMENT_LIBRARY.$side"
      export TDA_SORRY_AUDIT_MARKERS_FILE="$side_markers"
      export TDA_SORRY_AUDIT_EXPECTED_MODULES_FILE="$side_modules"
      unset TDA_SORRY_AUDIT_COMPARATOR_TARGETS_FILE
      if [ "$side" = Challenge ]; then
        export TDA_SORRY_AUDIT_COMPARATOR_TARGETS_FILE="$audit_dir/frontier-targets.txt"
      fi
      "$ROOT/scripts/lean.sh" lake env lean "$side_script"
    ); then
      die "$STATEMENT_LIBRARY.$side all-declarations sorryAx audit failed."
    fi
  done
fi

bwrap_path="$(command -v bwrap 2>/dev/null || true)"
[ -n "$bwrap_path" ] || die "bubblewrap (bwrap) is unavailable; refusing to run Comparator without its sandbox."
if [[ ${COMPARATOR_BWRAP+x} ]]; then
  [ -n "$COMPARATOR_BWRAP" ] || die "COMPARATOR_BWRAP is set but empty; unset it or name the default bwrap executable."
  if [[ "$COMPARATOR_BWRAP" != "bwrap" && "$COMPARATOR_BWRAP" != "$bwrap_path" ]]; then
    die "COMPARATOR_BWRAP must resolve to the default bwrap executable; refusing a sandbox override."
  fi
fi

# Probe the exact mount sequence `lake comparator` always performs before anything else
# (Lake/CLI/Check.lean's buildSandboxArgs: --unshare-all, then --ro-bind / /, then --tmpfs
# over /home, /root, /run/user and /tmp). A container can satisfy plain namespace creation and
# an unmasked /proc yet still lack a real /run/user directory: bwrap mounts tmpfs only over an
# existing mountpoint, and the preceding --ro-bind makes the whole tree read-only before it gets
# there, so a missing /run/user fails with "Can't mkdir /run/user: Read-only file system" deep
# inside Comparator's first sandboxed step. Report any such startup failure as exit 2 here,
# rather than letting Comparator's own ordinary rejection/build status (also exit 1) mask it.
if ! sandbox_probe_output="$(bwrap --unshare-all --ro-bind / / \
  --tmpfs /home --tmpfs /root --tmpfs /run/user --tmpfs /tmp \
  --proc /proc --dev /dev --die-with-parent --new-session /bin/true 2>&1)"; then
  printf 'ERROR: bubblewrap sandbox startup probe failed; refusing to run Comparator without its full sandbox.\n' >&2
  [ -z "$sandbox_probe_output" ] || printf '%s\n' "$sandbox_probe_output" >&2
  exit 2
fi

# Issue #951's incremental gate: every static check and the sandbox probe above have already
# run unconditionally. Skip only the heavyweight sandboxed `lake comparator` invocation itself
# when the caller (scripts/check-incremental.sh) has already established, from content-hashed
# keys covering both contracts, both statement subtrees, the ComparatorChallenge sources, and
# the solution module's own incremental-audit key, that prior runs passed with byte-identical
# inputs. Opt-in and additive: unset (the default, and always the case for the full gate), this
# changes nothing.
if [ "$package" = root ] && [ "${TDA_COMPARATOR_SKIP_SANDBOXED_RUN:-}" = 1 ]; then
  echo "Comparator sandboxed run skipped: content-hashed inputs have a recorded local pass."
  exit 0
fi

# Run through the repository's guarded Lean entry point, never a direct `lake` call: on top of
# the shared build lock, scripts/lean.sh also honours ${CODEX_STOP_FILE:-/tmp/codex-stop},
# checks memory headroom before starting, and resolves LEAN_NUM_THREADS (an explicit value is kept; unset
# leaves Lean's own default, with the detected CPU count reported for visibility; AGENTS.md
# "Commands"/"Execution defaults"). Sourcing
# scripts/lib/build-lock.sh directly, as a standalone invocation of this wrapper previously
# did, obtained the lock but skipped those other guards, which only the canonical
# scripts/check.sh pipeline provided when this step ran as part of it. No sandbox bypass,
# export override, or stale-export input is accepted by this wrapper, and scripts/lean.sh
# independently rejects -M/-j/--memory/--threads and a redirected Lake project/config.
if [ "$package" = root ]; then
  start="$(date +%s.%N)"
  if "$ROOT/scripts/lean.sh" lake comparator --config "$CONFIG"; then
    status=0
  else
    status=$?
  fi
  end="$(date +%s.%N)"
  awk -v start="$start" -v end="$end" \
    'BEGIN { printf "COMPARATOR CONTRACT TIMING — comparator.json: %.3f s\n", end - start }'
  case "$status" in
    0) ;;
    1) exit 1 ;; # Comparator rejection or build failure.
    2) exit 2 ;; # Comparator could not start (config, manifest, or sandbox prerequisite).
    *)
      printf 'ERROR: lake comparator returned unexpected exit status %s; refusing success.\n' "$status" >&2
      exit 2
      ;;
  esac
fi

start="$(date +%s.%N)"
if [ "$package" = root ]; then
  if "$ROOT/scripts/lean.sh" lake comparator --config "$STATEMENT_CONFIG"; then
    status=0
  else
    status=$?
  fi
  end="$(date +%s.%N)"
  awk -v start="$start" -v end="$end" \
    'BEGIN { printf "COMPARATOR CONTRACT TIMING — comparator-statements.json: %.3f s\n", end - start }'
else
  if (cd "$PROJECT" && "$ROOT/scripts/lean.sh" lake comparator --config "$STATEMENT_CONFIG"); then
    status=0
  else
    status=$?
  fi
  end="$(date +%s.%N)"
  awk -v start="$start" -v end="$end" \
    'BEGIN { printf "COMPARATOR CONTRACT TIMING — frontier/comparator-statements.json: %.3f s\n", end - start }'
fi
case "$status" in
  0) exit 0 ;;
  1) exit 1 ;; # Comparator rejection or build failure.
  2) exit 2 ;; # Comparator could not start (config, manifest, or sandbox prerequisite).
  *)
    printf 'ERROR: lake comparator returned unexpected exit status %s; refusing success.\n' "$status" >&2
    exit 2
    ;;
esac
