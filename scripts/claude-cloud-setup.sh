#!/usr/bin/env bash
# Paste this file's contents into an Anthropic-hosted Claude Code Setup Script.
# It is intentionally standalone: setup runs before the repository is guaranteed
# to be checked out, and cloud-session environment variables are not available.
set -Eeuo pipefail
umask 022

readonly ELAN_VERSION='4.2.4'
readonly ELAN_ARCHIVE='elan-x86_64-unknown-linux-gnu.tar.gz'
readonly ELAN_SHA256='42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63'
readonly ELAN_URL="https://github.com/leanprover/elan/releases/download/v${ELAN_VERSION}/${ELAN_ARCHIVE}"
readonly LEAN_TOOLCHAIN='leanprover/lean4:v4.37.0'
readonly MATHLIB_TAG='v4.37.0'
readonly MATHLIB_COMMIT='b19a33db3379b26e9dd8e640ee93c4f0548fca0a'
readonly MAX_SETUP_SECONDS=250
# General-purpose workflow skills that scripts/preflight.sh looks for under ~/.claude/skills. The commit is a
# reviewed pin, never a branch; the overrides exist for isolated smoke tests only.
readonly SKILLS_REPO_URL="${TDA_CLAUDE_SETUP_SKILLS_URL:-https://github.com/t-uda/skills.git}"
readonly SKILLS_COMMIT="${TDA_CLAUDE_SETUP_SKILLS_COMMIT:-0b972c72b823fc8bdf107728331d0ffebc152991}"
readonly SKILLS_NAMES=(github-driven-workflow github-loop-engineering lean-formalization-discipline)
readonly SKILLS_STAGE_LIMIT=40

# The override exists for isolated smoke tests. Anthropic setup leaves this unset.
readonly CACHE_ROOT="${TDA_CLAUDE_SETUP_ROOT:-${HOME:?HOME must be set}/.cache/tda-lib-claude-setup}"
readonly PROJECT_DIR="$CACHE_ROOT/project"
readonly LOG_DIR="$CACHE_ROOT/logs"
readonly STATUS_FILE="$CACHE_ROOT/STATUS.txt"
readonly INSTRUCTIONS_FILE="$CACHE_ROOT/INSTRUCTIONS.txt"
readonly CACHE_CHECKSUM_FILE="$CACHE_ROOT/mathlib-cache.sha256"
readonly ELAN_HOME="$HOME/.elan"
readonly MATHLIB_CACHE_DIR="$HOME/.cache/mathlib"
readonly SKILLS_DIR="$HOME/.claude/skills"
readonly SKILLS_SRC_DIR="$CACHE_ROOT/tmp/skills-src"
# Where bwrap and apt-get are looked up. The override exists for isolated smoke tests.
readonly SANDBOX_SEARCH_PATH="${TDA_CLAUDE_SETUP_SANDBOX_PATH:-$PATH}"
readonly START_EPOCH="$(date +%s)"

ELAN_STATUS='not-attempted'
LEAN_STATUS='not-attempted'
PACKAGES_STATUS='not-attempted'
CACHE_STATUS='not-attempted'
SANDBOX_STATUS='not-attempted'
SKILLS_STATUS='not-attempted'
SKILLS_COMMIT_FOUND='unknown'
SKILL_RESULTS=('not-attempted' 'not-attempted' 'not-attempted')
ELAN_VERSION_FOUND='unknown'
ELAN_SECONDS=0
LEAN_SECONDS=0
CACHE_SECONDS=0
CACHE_HASH_SECONDS=0
SANDBOX_SECONDS=0
SKILLS_SECONDS=0
ELAN_DETAIL='not attempted'
LEAN_DETAIL='not attempted'
PACKAGES_DETAIL='not attempted'
CACHE_DETAIL='not attempted'
SANDBOX_DETAIL='not attempted'
SKILLS_DETAIL='not attempted'
CACHE_ARCHIVE_COUNT=0
CACHE_OLEAN_COUNT=0

skills_status_lines() {
  local i
  for i in "${!SKILLS_NAMES[@]}"; do
    printf 'skill_%s=%s\n' "${SKILLS_NAMES[$i]}" "${SKILL_RESULTS[$i]}"
  done
}

write_status() {
  local tmp="$STATUS_FILE.tmp"
  local elapsed now state
  now="$(date +%s)"
  elapsed=$((now - START_EPOCH))
  state='partial'
  if [[ "$ELAN_STATUS" == 'ready' && "$LEAN_STATUS" == 'ready' && \
        "$PACKAGES_STATUS" == 'ready' && "$CACHE_STATUS" == 'complete' ]]; then
    state='warm'
  fi
  cat > "$tmp" <<EOF
format=1
state=$state
lean_toolchain=$LEAN_TOOLCHAIN
elan_version_requested=$ELAN_VERSION
elan_version_found=$ELAN_VERSION_FOUND
mathlib_tag=$MATHLIB_TAG
mathlib_commit=$MATHLIB_COMMIT
lean_toolchain_status=$LEAN_STATUS
lean_toolchain_seconds=$LEAN_SECONDS
lean_toolchain_detail=$LEAN_DETAIL
elan_status=$ELAN_STATUS
elan_seconds=$ELAN_SECONDS
elan_detail=$ELAN_DETAIL
packages_status=$PACKAGES_STATUS
packages_detail=$PACKAGES_DETAIL
mathlib_cache_status=$CACHE_STATUS
mathlib_cache_seconds=$CACHE_SECONDS
mathlib_cache_hash_seconds=$CACHE_HASH_SECONDS
mathlib_cache_detail=$CACHE_DETAIL
mathlib_ltar_count=$CACHE_ARCHIVE_COUNT
prepared_olean_count=$CACHE_OLEAN_COUNT
sandbox_status=$SANDBOX_STATUS
sandbox_seconds=$SANDBOX_SECONDS
sandbox_detail=$SANDBOX_DETAIL
skills_status=$SKILLS_STATUS
skills_seconds=$SKILLS_SECONDS
skills_detail=$SKILLS_DETAIL
skills_repo=$SKILLS_REPO_URL
skills_commit_requested=$SKILLS_COMMIT
skills_commit_found=$SKILLS_COMMIT_FOUND
skills_dir=$SKILLS_DIR
$(skills_status_lines)
setup_elapsed_seconds=$elapsed
setup_work_budget_seconds=$MAX_SETUP_SECONDS
project_dir=$PROJECT_DIR
mathlib_cache_dir=$MATHLIB_CACHE_DIR
logs_dir=$LOG_DIR
EOF
  mv -f "$tmp" "$STATUS_FILE"
}

write_instructions() {
  cat > "$INSTRUCTIONS_FILE.tmp" <<EOF
This file describes the preparation snapshot; read STATUS.txt for the measured
stage results. A snapshot is fully warm only when state=warm and every stage is
ready/complete. Partial downloads or a partial cache are not a warm cache.

In a fresh tda-lib checkout, run:
  bash scripts/claude-cloud-activate.sh
Then run the repository's normal cache bootstrap:
  bash scripts/bootstrap.sh

The activation helper checks the current lean-toolchain, lakefile.toml, and
lake-manifest.json against this prepared project's exact files before reusing
dependency sources, verifies package revisions and cleanliness, and checks the
saved mathlib archive checksums. Exit 2 or 4 means stop and report a pin/path
conflict. Exit 3 means inspect STATUS.txt: if Lean is ready, bootstrap may
complete the pin-checked cache; if bootstrap fails, stop before a full Lake
build that could cold-build mathlib. Report the failed stage and its log under
logs/.

The full gate scripts/check.sh ends with the Comparator step, which refuses to
run without the bubblewrap sandbox (bwrap). STATUS.txt records it separately as
sandbox_status; it does not affect state. If sandbox_status is not ready and
bwrap is not on PATH, install the bubblewrap package before a full
scripts/check.sh. Do not skip or bypass the Comparator step.

The workflow skills github-driven-workflow, github-loop-engineering and
lean-formalization-discipline are copied from t-uda/skills at the commit named by
skills_commit_requested into ~/.claude/skills. STATUS.txt records them separately
(skills_status and one skill_<name> line per skill); they do not affect state. A
skill recorded as conflict was left untouched because a different directory already
existed; report it instead of replacing it. When skills_status is not ready and
scripts/preflight.sh reports a skill MISSING, install it from that commit.

Readers of the shared prepared packages should run git as
GIT_OPTIONAL_LOCKS=0 git ... (for example status), so that reading does not refresh
the index of a snapshot shared between sessions.
EOF
  mv -f "$INSTRUCTIONS_FILE.tmp" "$INSTRUCTIONS_FILE"
}

run_bounded() {
  local name="$1" stage_limit="$2" log_file="$3"
  shift 3
  local elapsed remaining allowance started rc
  LAST_STAGE_SECONDS=0
  elapsed=$(( $(date +%s) - START_EPOCH ))
  remaining=$((MAX_SETUP_SECONDS - elapsed))
  allowance="$stage_limit"
  (( allowance > remaining )) && allowance="$remaining"
  if (( allowance <= 0 )); then
    printf '%s: skipped; setup time budget exhausted\n' "$name" > "$log_file"
    printf '%s: skipped (setup time budget exhausted)\n' "$name"
    return 124
  fi
  printf '==> %s (time limit %ss)\n' "$name" "$allowance"
  started="$(date +%s)"
  if timeout --signal=TERM --kill-after=5 "${allowance}s" "$@" > "$log_file" 2>&1; then
    rc=0
  else
    rc=$?
  fi
  LAST_STAGE_SECONDS=$(( $(date +%s) - started ))
  printf '==> %s finished in %ss (exit %s; log %s)\n' \
    "$name" "$LAST_STAGE_SECONDS" "$rc" "$log_file"
  return "$rc"
}

verify_manifest_packages() {
  python3 -I -B - "$PROJECT_DIR/lake-manifest.json" "$PROJECT_DIR/.lake/packages" <<'PY'
import json
import subprocess
import sys
from pathlib import Path

manifest = json.loads(Path(sys.argv[1]).read_text())
packages_dir = Path(sys.argv[2])
bad = []
for package in manifest["packages"]:
    path = packages_dir / package["name"]
    result = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "HEAD"],
        check=False, capture_output=True, text=True,
    )
    dirty = subprocess.run(
        ["git", "-C", str(path), "diff", "--quiet", "HEAD", "--"],
        check=False, capture_output=True,
    )
    staged = subprocess.run(
        ["git", "-C", str(path), "diff", "--cached", "--quiet"],
        check=False, capture_output=True,
    )
    status = subprocess.run(
        ["git", "-C", str(path), "status", "--porcelain", "--untracked-files=all"],
        check=False, capture_output=True, text=True,
    )
    if (result.returncode or result.stdout.strip() != package["rev"] or
            dirty.returncode or staged.returncode or status.returncode or status.stdout.strip()):
        bad.append(f"{package['name']} expected {package['rev']}")
if bad:
    print("Pinned packages are incomplete or at the wrong revision:", file=sys.stderr)
    print("\n".join(bad), file=sys.stderr)
    raise SystemExit(1)
PY
}

find_sandbox_tool() {
  PATH="$SANDBOX_SEARCH_PATH" command -v "$1" 2>/dev/null
}

handle_unexpected_error() {
  local rc=$?
  trap - ERR
  if [[ "$ELAN_STATUS" == 'not-attempted' ]]; then ELAN_STATUS='incomplete'; fi
  if [[ "$LEAN_STATUS" == 'not-attempted' ]]; then LEAN_STATUS='blocked'; fi
  if [[ "$PACKAGES_STATUS" == 'not-attempted' ]]; then PACKAGES_STATUS='blocked'; fi
  CACHE_STATUS='incomplete'
  CACHE_DETAIL="setup stopped on an unexpected command failure (exit $rc)"
  if [[ "$SANDBOX_STATUS" != 'ready' ]]; then
    SANDBOX_STATUS='incomplete'
    SANDBOX_DETAIL='setup stopped before the sandbox stage finished'
  fi
  if [[ "$SKILLS_STATUS" == 'not-attempted' ]]; then
    SKILLS_STATUS='incomplete'
    SKILLS_DETAIL='setup stopped before the skills stage finished'
  fi
  write_status 2>/dev/null || true
  write_instructions 2>/dev/null || true
  printf 'Claude cloud setup stopped unexpectedly (exit %s); see %s if it was saved.\n' \
    "$rc" "$STATUS_FILE" >&2
  exit 0
}

if ! mkdir -p "$CACHE_ROOT" "$LOG_DIR" "$PROJECT_DIR" "$MATHLIB_CACHE_DIR"; then
  printf 'Claude cloud setup could not create its cache paths under %s; no cache was prepared.\n' \
    "$CACHE_ROOT" >&2
  exit 0
fi
trap handle_unexpected_error ERR
write_instructions
write_status

missing_tools=()
for tool in curl sha256sum tar timeout git python3 find grep awk; do
  command -v "$tool" >/dev/null 2>&1 || missing_tools+=("$tool")
done
if ((${#missing_tools[@]})); then
  ELAN_STATUS='blocked'
  LEAN_STATUS='blocked'
  PACKAGES_STATUS='blocked'
  CACHE_STATUS='blocked'
  ELAN_DETAIL="missing utilities: ${missing_tools[*]}"
  LEAN_DETAIL='blocked by missing utilities'
  PACKAGES_DETAIL='blocked by missing utilities'
  CACHE_DETAIL='blocked by missing utilities'
  SANDBOX_STATUS='blocked'
  SANDBOX_DETAIL='blocked by missing utilities'
  SKILLS_STATUS='blocked'
  SKILLS_DETAIL='blocked by missing utilities'
  write_status
  printf 'Claude cloud setup is partial (%s). See %s\n' \
    "$ELAN_DETAIL" "$STATUS_FILE"
  exit 0
fi

export ELAN_HOME
export PATH="$ELAN_HOME/bin:$PATH"
mkdir -p "$ELAN_HOME"

ELAN_STAGE_STARTED="$(date +%s)"
if [[ -x "$ELAN_HOME/bin/elan" ]]; then
  if ELAN_VERSION_FOUND="$("$ELAN_HOME/bin/elan" --version 2>&1)" &&
     [[ "$ELAN_VERSION_FOUND" == "elan $ELAN_VERSION"* ]]; then
    ELAN_STATUS='ready'
    ELAN_DETAIL='reused the existing pinned Elan installation'
  else
    ELAN_STATUS='blocked'
    ELAN_DETAIL="existing Elan differs from pinned v$ELAN_VERSION; left untouched"
  fi
else
  archive="$CACHE_ROOT/downloads/$ELAN_ARCHIVE"
  mkdir -p "$(dirname "$archive")"
  if [[ -f "$archive" ]] && printf '%s  %s\n' "$ELAN_SHA256" "$archive" | \
      sha256sum --check --status -; then
    printf '==> Reusing verified Elan archive %s\n' "$archive"
  else
    part="$archive.part"
    if run_bounded 'elan archive download' 35 "$LOG_DIR/elan-download.log" \
        curl --fail --location --silent --show-error --connect-timeout 10 \
        --max-time 35 --retry 1 --retry-delay 1 --output "$part" "$ELAN_URL"; then
      :
    else
      rc=$?
      ELAN_STATUS='incomplete'
      ELAN_DETAIL="archive download failed or timed out (exit $rc)"
    fi
    if [[ -f "$part" ]]; then
      if printf '%s  %s\n' "$ELAN_SHA256" "$part" | sha256sum --check --status -; then
        mv -f "$part" "$archive"
      else
        rm -f "$part"
        ELAN_STATUS='incomplete'
        ELAN_DETAIL='Elan archive checksum did not match the pinned release digest'
      fi
    fi
  fi
  if [[ -f "$archive" ]] && printf '%s  %s\n' "$ELAN_SHA256" "$archive" | \
      sha256sum --check --status -; then
    unpack_dir="$CACHE_ROOT/tmp/elan-unpack"
    mkdir -p "$unpack_dir"
    if run_bounded 'elan archive extraction' 10 "$LOG_DIR/elan-extract.log" \
        tar -xzf "$archive" -C "$unpack_dir"; then
      if [[ -x "$unpack_dir/elan-init" ]] && \
         run_bounded 'elan installation' 25 "$LOG_DIR/elan-install.log" \
           env ELAN_HOME="$ELAN_HOME" "$unpack_dir/elan-init" -y \
             --no-modify-path --default-toolchain none; then
        if [[ -x "$ELAN_HOME/bin/elan" ]] && \
           ELAN_VERSION_FOUND="$("$ELAN_HOME/bin/elan" --version 2>&1)" && \
           [[ "$ELAN_VERSION_FOUND" == "elan $ELAN_VERSION"* ]]; then
          ELAN_STATUS='ready'
          ELAN_DETAIL='installed the checksum-verified pinned Elan release'
        else
          ELAN_STATUS='incomplete'
          ELAN_DETAIL='elan-init completed but the pinned elan binary did not verify'
        fi
      else
        ELAN_STATUS='incomplete'
        ELAN_DETAIL='elan-init was missing or failed; see logs/elan-install.log'
      fi
    else
      ELAN_STATUS='incomplete'
      ELAN_DETAIL='Elan archive extraction failed; see logs/elan-extract.log'
    fi
  fi
fi
ELAN_SECONDS=$(( $(date +%s) - ELAN_STAGE_STARTED ))
write_status

LEAN_STAGE_STARTED="$(date +%s)"
if [[ "$ELAN_STATUS" == 'ready' ]]; then
  if "$ELAN_HOME/bin/elan" toolchain list 2>/dev/null | \
      awk -v wanted="$LEAN_TOOLCHAIN" '$1 == wanted { found = 1 } END { exit !found }'; then
    LEAN_STATUS='checking'
    LEAN_DETAIL='found the exact toolchain registration; verifying Lean and Lake binaries'
  elif run_bounded 'Lean toolchain install' 115 "$LOG_DIR/lean-toolchain.log" \
      "$ELAN_HOME/bin/elan" toolchain install "$LEAN_TOOLCHAIN"; then
    LEAN_STATUS='checking'
    LEAN_DETAIL='toolchain install returned success; verifying Lean and Lake binaries'
  else
    rc=$?
    LEAN_STATUS='incomplete'
    LEAN_DETAIL="toolchain install failed or timed out (exit $rc)"
  fi
  if [[ "$LEAN_STATUS" == 'checking' ]]; then
    if run_bounded 'Lean/Lake version verification' 10 "$LOG_DIR/lean-version.log" \
        bash -c '"$1" run "$2" lean --version && "$1" run "$2" lake --version' \
          _ "$ELAN_HOME/bin/elan" "$LEAN_TOOLCHAIN"; then
      if grep -Fq 'Lean (version 4.37.0,' "$LOG_DIR/lean-version.log" && \
         grep -Fq '(Lean version 4.37.0)' "$LOG_DIR/lean-version.log"; then
        LEAN_STATUS='ready'
        LEAN_DETAIL='Lean and Lake binaries both verified as 4.37.0'
      else
        LEAN_STATUS='incomplete'
        LEAN_DETAIL='Lean/Lake version output did not match 4.37.0; see logs/lean-version.log'
      fi
    else
      rc=$?
      LEAN_STATUS='incomplete'
      LEAN_DETAIL="Lean/Lake verification failed or timed out (exit $rc)"
    fi
  fi
  LEAN_SECONDS=$(( $(date +%s) - LEAN_STAGE_STARTED ))
else
  LEAN_STATUS='blocked'
  LEAN_DETAIL='blocked because the pinned Elan install is unavailable'
fi
write_status

# This exact project copy makes cache downloads independent of checkout paths and
# repository credentials. Keep the embedded files in sync with the tracked pins.
cat > "$PROJECT_DIR/lean-toolchain" <<'TDA_LEAN_TOOLCHAIN'
leanprover/lean4:v4.37.0
TDA_LEAN_TOOLCHAIN
cat > "$PROJECT_DIR/lakefile.toml" <<'TDA_LAKEFILE'
name = "TDA"
version = "0.7.1"
description = "Lean 4 formalizations of topological data analysis, with verified finite persistent homology computation."
keywords = ["math", "topology", "topological-data-analysis", "persistent-homology", "software-verification"]
license = "Apache-2.0"
defaultTargets = ["TDA"]
# mathlib is declared as designed for the module system; the library's files are ordinary
# (non-`module`) Lean files, so Lake's per-import warning about that mixing is switched off.
allowNonModules = true

[leanOptions]
autoImplicit = false   # an unbound variable must be an error, never a silent ∀

# The tag selects the mathlib release; the resolved commit is pinned in lake-manifest.json.
# Bumping either is an infrastructure Issue, never a side effect of other work.
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "v4.37.0"

[[lean_lib]]
name = "TDA"

# Native erosion fixture (Issue #1063). Not in defaultTargets: the ordinary build and the
# hosted `check` do not build it; `scripts/run-erosion-fixture.sh` builds and runs it.
[[lean_exe]]
name = "erosion-fixture"
root = "Bench.ErosionFixture"

# Frozen Comparator reference library for the bounded pilot (Issue #855). Not in
# defaultTargets: it is not part of the ordinary build and imports mathlib only, never TDA
# (docs/adr/0003-comparator-pilot-contract.md; scripts/check-comparator.sh enforces the
# import boundary).
[[lean_lib]]
name = "ComparatorChallenge"

# Statement-only Comparator targets share production definitions; the two roots stay separate
# so the reference challenge never imports its solution.
[[lean_lib]]
name = "ComparatorStatements"
roots = ["ComparatorStatements.Challenge", "ComparatorStatements.Solution"]
TDA_LAKEFILE
cat > "$PROJECT_DIR/lake-manifest.json" <<'TDA_LAKE_MANIFEST'
{"version": "1.3.0",
 "packagesDir": ".lake/packages",
 "packages":
 [{"url": "https://github.com/leanprover-community/mathlib4.git",
   "type": "git",
   "subDir": null,
   "scope": "",
   "rev": "b19a33db3379b26e9dd8e640ee93c4f0548fca0a",
   "name": "mathlib",
   "manifestFile": "lake-manifest.json",
   "inputRev": "v4.37.0",
   "inherited": false,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/leanprover-community/plausible",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "a8bf4891aaf66ddc65658bd750547a9bf92d24e9",
   "name": "plausible",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/LeanSearchClient",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c",
   "name": "LeanSearchClient",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/import-graph",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4",
   "name": "importGraph",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/ProofWidgets4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "b73b2425e20b658d63cd5ae2ed30be6348834470",
   "name": "proofwidgets",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/leanprover-community/aesop",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2",
   "name": "aesop",
   "manifestFile": "lake-manifest.json",
   "inputRev": "master",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/quote4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "18f91fdfbd847b5caa9f53cab0431d61a070bb7e",
   "name": "Qq",
   "manifestFile": "lake-manifest.json",
   "inputRev": "master",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/batteries",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "18769424d1fbdc9c879be31a1c59d2f3aa5622b1",
   "name": "batteries",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover/lean4-cli",
   "type": "git",
   "subDir": null,
   "scope": "leanprover",
   "rev": "34f029c3662d55f9d83b8231c636030769aaa555",
   "name": "Cli",
   "manifestFile": "lake-manifest.json",
   "inputRev": "v4.37.0",
   "inherited": true,
   "configFile": "lakefile.toml"}],
 "name": "TDA",
 "lakeDir": ".lake",
 "fixedToolchain": false}
TDA_LAKE_MANIFEST

if [[ "$LEAN_STATUS" == 'ready' ]]; then
  export LEAN_NUM_THREADS=1
  export MATHLIB_CACHE_DIR
  mkdir -p "$PROJECT_DIR/.lake"
  if run_bounded 'pinned mathlib cache get' 210 "$LOG_DIR/mathlib-cache.log" \
      bash -c 'cd "$1" && "$2" exe cache get' _ "$PROJECT_DIR" "$ELAN_HOME/bin/lake"; then
    CACHE_SECONDS="$LAST_STAGE_SECONDS"
    if verify_manifest_packages > "$LOG_DIR/package-revisions.log" 2>&1; then
      PACKAGES_STATUS='ready'
      PACKAGES_DETAIL='all packages are checked out at the lake-manifest.json commits'
    else
      PACKAGES_STATUS='incomplete'
      PACKAGES_DETAIL='one or more packages are missing, dirty, or do not match the manifest'
    fi
    CACHE_ARCHIVE_COUNT="$(find "$MATHLIB_CACHE_DIR" -type f -name '*.ltar' 2>/dev/null | wc -l | tr -d ' ')"
    CACHE_OLEAN_COUNT="$(find "$PROJECT_DIR/.lake" -type f -name '*.olean' 2>/dev/null | wc -l | tr -d ' ')"
    if [[ "$PACKAGES_STATUS" == 'ready' && "$CACHE_ARCHIVE_COUNT" -gt 0 ]] && \
       ! grep -Eq 'Warning: some files were not found|download\(s\) failed|Downloading .* files failed|No container URLs configured' "$LOG_DIR/mathlib-cache.log"; then
      if run_bounded 'mathlib cache checksum manifest' 20 "$LOG_DIR/mathlib-cache-checksum.log" \
          bash -c 'set -euo pipefail; find "$1" -type f -name "*.ltar" -print0 | sort -z | xargs -0 sha256sum > "$2"' \
            _ "$MATHLIB_CACHE_DIR" "$CACHE_CHECKSUM_FILE.tmp"; then
        CACHE_HASH_SECONDS="$LAST_STAGE_SECONDS"
        checksum_count="$(wc -l < "$CACHE_CHECKSUM_FILE.tmp" | tr -d ' ')"
        if [[ "$checksum_count" == "$CACHE_ARCHIVE_COUNT" && "$checksum_count" -gt 0 ]]; then
          mv -f "$CACHE_CHECKSUM_FILE.tmp" "$CACHE_CHECKSUM_FILE"
          CACHE_STATUS='complete'
          CACHE_DETAIL='cache command succeeded without misses and every archive has a checksum'
        else
          rm -f "$CACHE_CHECKSUM_FILE.tmp"
          CACHE_STATUS='incomplete'
          CACHE_DETAIL='cache archive checksum manifest did not cover every archive'
        fi
      else
        rc=$?
        CACHE_HASH_SECONDS="${LAST_STAGE_SECONDS:-0}"
        rm -f "$CACHE_CHECKSUM_FILE.tmp"
        CACHE_STATUS='incomplete'
        CACHE_DETAIL="cache checksum manifest failed or timed out (exit $rc)"
      fi
    else
      CACHE_STATUS='incomplete'
      CACHE_DETAIL='cache was partial or could not be confirmed complete; see logs/mathlib-cache.log'
    fi
  else
    rc=$?
    CACHE_SECONDS="${LAST_STAGE_SECONDS:-0}"
    CACHE_STATUS='incomplete'
    CACHE_DETAIL="cache get failed, missed artifacts, or timed out (exit $rc); see logs/mathlib-cache.log"
    if verify_manifest_packages > "$LOG_DIR/package-revisions.log" 2>&1; then
      PACKAGES_STATUS='ready'
      PACKAGES_DETAIL='all packages are checked out at the lake-manifest.json commits despite cache failure'
    else
      PACKAGES_STATUS='incomplete'
      PACKAGES_DETAIL='one or more packages are missing, dirty, or do not match the manifest'
    fi
    CACHE_ARCHIVE_COUNT="$(find "$MATHLIB_CACHE_DIR" -type f -name '*.ltar' 2>/dev/null | wc -l | tr -d ' ')"
    CACHE_OLEAN_COUNT="$(find "$PROJECT_DIR/.lake" -type f -name '*.olean' 2>/dev/null | wc -l | tr -d ' ')"
  fi
else
  PACKAGES_STATUS='blocked'
  CACHE_STATUS='blocked'
  PACKAGES_DETAIL='blocked because the exact Lean toolchain is unavailable'
  CACHE_DETAIL='blocked because the exact Lean toolchain is unavailable'
fi

# The companion skills stage comes after the cache stages so that it never takes time from
# them, and before the sandbox stage. Its result never enters the cache state: a failure here
# leaves a warm snapshot warm, and a cold cache is not hidden by installed skills.
skills_step() {
  local name="$1" sub_limit="$2" log_file="$3" spent allowance
  shift 3
  spent=$(( $(date +%s) - SKILLS_STAGE_STARTED ))
  allowance=$((SKILLS_STAGE_LIMIT - spent))
  if (( sub_limit < allowance )); then allowance="$sub_limit"; fi
  if (( allowance <= 0 )); then
    printf '%s: skipped; skills stage time limit reached\n' "$name" > "$log_file"
    printf '%s: skipped (skills stage time limit reached)\n' "$name"
    return 124
  fi
  run_bounded "$name" "$allowance" "$log_file" "$@"
}

# Exit 0 only when both directory trees hold the same entries, file contents and link targets.
skill_trees_equal() {
  python3 -I -B - "$1" "$2" <<'PY'
import hashlib
import os
import sys


def tree(root):
    entries = {}
    for base, dirs, files in os.walk(root):
        for name in dirs + files:
            path = os.path.join(base, name)
            rel = os.path.relpath(path, root)
            if os.path.islink(path):
                entries[rel] = ("link", os.readlink(path))
            elif os.path.isdir(path):
                entries[rel] = ("dir", "")
            else:
                with open(path, "rb") as handle:
                    entries[rel] = ("file", hashlib.sha256(handle.read()).hexdigest())
    return entries


try:
    same = tree(sys.argv[1]) == tree(sys.argv[2])
except OSError:
    same = False
raise SystemExit(0 if same else 1)
PY
}

install_companion_skills() {
  local i name source target rc found
  local failed=0 conflicts=0 installed=0 present=0
  rm -rf "$SKILLS_SRC_DIR"
  if [[ ! "$SKILLS_COMMIT" =~ ^[0-9a-f]{40}$ ]]; then
    SKILLS_STATUS='blocked'
    SKILLS_DETAIL='the skills pin is not a full 40-character commit id'
    return 0
  fi
  mkdir -p "$(dirname "$SKILLS_SRC_DIR")"
  if skills_step 'skills clone and checkout' 25 "$LOG_DIR/skills-clone.log" \
      env GIT_TERMINAL_PROMPT=0 bash -c \
        'git clone --quiet --no-checkout -- "$1" "$2" && git -C "$2" checkout --quiet --detach "$3"' \
        _ "$SKILLS_REPO_URL" "$SKILLS_SRC_DIR" "$SKILLS_COMMIT"; then
    :
  else
    rc=$?
    SKILLS_STATUS='incomplete'
    SKILLS_DETAIL="skills clone or checkout of the pinned commit failed or timed out (exit $rc); see logs/skills-clone.log"
    rm -rf "$SKILLS_SRC_DIR"
    return 0
  fi
  if found="$(git -C "$SKILLS_SRC_DIR" rev-parse HEAD 2>/dev/null)"; then
    SKILLS_COMMIT_FOUND="$found"
  fi
  if [[ "$SKILLS_COMMIT_FOUND" != "$SKILLS_COMMIT" ]]; then
    SKILLS_STATUS='incomplete'
    SKILLS_DETAIL="checked-out commit $SKILLS_COMMIT_FOUND does not match the pin; nothing was copied"
    rm -rf "$SKILLS_SRC_DIR"
    return 0
  fi
  for i in "${!SKILLS_NAMES[@]}"; do
    name="${SKILLS_NAMES[$i]}"
    source="$SKILLS_SRC_DIR/skills/$name"
    target="$SKILLS_DIR/$name"
    if [[ -L "$source" || ! -f "$source/SKILL.md" ]]; then
      SKILL_RESULTS[$i]='missing-in-source'
      failed=$((failed + 1))
    elif [[ -e "$target" || -L "$target" ]]; then
      # Never replace an existing skill; an identical copy from an earlier run is fine.
      if skill_trees_equal "$source" "$target"; then
        SKILL_RESULTS[$i]='present'
        present=$((present + 1))
      else
        SKILL_RESULTS[$i]='conflict'
        conflicts=$((conflicts + 1))
      fi
    elif skills_step "skill install $name" 10 "$LOG_DIR/skill-install-$name.log" \
        sh "$SKILLS_SRC_DIR/scripts/install-skill.sh" "$name" claude "$HOME" --copy; then
      if [[ -f "$target/SKILL.md" ]] && skill_trees_equal "$source" "$target"; then
        SKILL_RESULTS[$i]='installed'
        installed=$((installed + 1))
      else
        SKILL_RESULTS[$i]='failed'
        failed=$((failed + 1))
      fi
    else
      rc=$?
      if (( rc == 2 )); then
        SKILL_RESULTS[$i]='conflict'
        conflicts=$((conflicts + 1))
      else
        SKILL_RESULTS[$i]='failed'
        failed=$((failed + 1))
      fi
    fi
  done
  rm -rf "$SKILLS_SRC_DIR"
  SKILLS_DETAIL="installed=$installed present=$present conflict=$conflicts failed=$failed at the pinned commit; see logs/skill-install-*.log"
  if (( failed > 0 )); then
    SKILLS_STATUS='incomplete'
  elif (( conflicts > 0 )); then
    SKILLS_STATUS='conflict'
  else
    SKILLS_STATUS='ready'
  fi
  return 0
}

SKILLS_STAGE_STARTED="$(date +%s)"
install_companion_skills
SKILLS_SECONDS=$(( $(date +%s) - SKILLS_STAGE_STARTED ))
write_status

# scripts/check.sh ends with the Comparator step, which refuses to run without the
# bubblewrap sandbox. This stage comes last so that it never takes time from the cache,
# and its result does not enter the cache state.
SANDBOX_STAGE_STARTED="$(date +%s)"
if find_sandbox_tool bwrap >/dev/null; then
  SANDBOX_STATUS='ready'
  SANDBOX_DETAIL='bubblewrap (bwrap) was already installed'
elif apt_get="$(find_sandbox_tool apt-get)"; then
  if run_bounded 'bubblewrap install' 45 "$LOG_DIR/bubblewrap-install.log" \
      env DEBIAN_FRONTEND=noninteractive bash -c \
        '"$1" update && "$1" install -y --no-install-recommends bubblewrap' _ "$apt_get"; then
    if find_sandbox_tool bwrap >/dev/null; then
      SANDBOX_STATUS='ready'
      SANDBOX_DETAIL='installed the bubblewrap package with apt-get'
    else
      SANDBOX_STATUS='incomplete'
      SANDBOX_DETAIL='apt-get succeeded but bwrap is not on PATH; see logs/bubblewrap-install.log'
    fi
  else
    rc=$?
    SANDBOX_STATUS='incomplete'
    SANDBOX_DETAIL="bubblewrap install failed, was skipped or timed out (exit $rc)"
    SANDBOX_DETAIL="$SANDBOX_DETAIL; see logs/bubblewrap-install.log"
  fi
else
  SANDBOX_STATUS='unavailable'
  SANDBOX_DETAIL='bwrap is not installed and apt-get is unavailable'
fi
SANDBOX_SECONDS=$(( $(date +%s) - SANDBOX_STAGE_STARTED ))

write_status
write_instructions
printf 'Claude cloud setup state: %s\n' \
  "$(sed -n 's/^state=//p' "$STATUS_FILE")"
printf 'Status: %s\nInstructions: %s\nLogs: %s\n' \
  "$STATUS_FILE" "$INSTRUCTIONS_FILE" "$LOG_DIR"
printf 'Stages: elan=%s lean=%s packages=%s mathlib-cache=%s skills=%s sandbox=%s\n' \
  "$ELAN_STATUS" "$LEAN_STATUS" "$PACKAGES_STATUS" "$CACHE_STATUS" "$SKILLS_STATUS" "$SANDBOX_STATUS"
exit 0
