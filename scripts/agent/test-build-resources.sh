#!/usr/bin/env bash
# Real lock descriptors, fake workloads; no Lean execution or cache writes.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
python3 -I -B - "$ROOT" <<'PY'
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import tomllib

source = Path(sys.argv[1])
frontier_config = (source / 'frontier/lakefile.toml').read_bytes()
frontier_manifest = json.loads((source / 'frontier/lake-manifest.json').read_bytes())
assert tomllib.loads(frontier_config.decode()).get('packagesDir', '.lake/packages') == '.lake/packages'
assert frontier_manifest['packagesDir'] == '.lake/packages'
with tempfile.TemporaryDirectory(prefix='lean-resources-') as temporary:
    base = Path(temporary)
    def workspace(name):
        root = base / name
        (root / 'scripts/lib').mkdir(parents=True)
        for filename in ('build-lock.sh', 'build-resources.py', 'lake-artifact-cache.sh'):
            (root / 'scripts/lib' / filename).write_bytes((source / 'scripts/lib' / filename).read_bytes())
        return root
    a, b = workspace('a space'), workspace('b')
    test_bin = base / 'bin'
    test_bin.mkdir()
    flock = test_bin / 'flock'
    flock.write_text(
        f'#!/usr/bin/env -S {sys.executable} -I -B\n'
        'import fcntl, os, sys\n'
        '*options, descriptor = sys.argv[1:]\n'
        'mode = fcntl.LOCK_SH if options == ["-s"] else fcntl.LOCK_EX\n'
        'descriptor = int(descriptor)\n'
        'try:\n'
        '    fcntl.flock(descriptor, mode | fcntl.LOCK_NB)\n'
        'except BlockingIOError:\n'
        '    open(os.environ["TEST_LOCK_CONTENDED"], "a").close()\n'
        '    fcntl.flock(descriptor, mode)\n'
    )
    flock.chmod(0o755)

    def run(root, code, cache_dir=None, contention=None, **kwargs):
        env = dict(os.environ, ROOT=str(root))
        env.pop('LEAN_RESOURCE_LOCK_FDS', None)
        env.pop('LAKE_CACHE_DIR', None)
        env.pop('LAKE_ARTIFACT_CACHE', None)
        env.pop('LAKE_RESTORE_ARTIFACTS', None)
        if cache_dir is not None:
            env['LAKE_CACHE_DIR'] = str(cache_dir)
        if contention is not None:
            env['PATH'] = f"{test_bin}{os.pathsep}{env['PATH']}"
            env['TEST_LOCK_CONTENDED'] = str(contention)
        return subprocess.Popen(['bash', '-c', '. "$ROOT/scripts/lib/build-lock.sh"; ' + code], env=env, **kwargs)
    def wait_file(path, process):
        end = time.monotonic() + 5
        while not path.exists():
            assert process.poll() is None, 'holder failed before ready'
            assert time.monotonic() < end, 'holder did not become ready'
            time.sleep(.01)
    def pair(shared, cache_dir=None):
        ready, done, release, contended = [base / name for name in ('ready', 'done', 'release', 'contended')]
        for p in (ready, done, release, contended):
            p.unlink(missing_ok=True)
        first = run(a, f'touch "{ready}"; while [ ! -e "{release}" ]; do sleep .02; done', cache_dir)
        second = None
        try:
            wait_file(ready, first)
            second = run(b, f'touch "{done}"', cache_dir, contention=contended)
            if shared:
                wait_file(contended, second)
                assert not done.exists(), 'shared resource overlapped'
            else:
                assert second.wait(timeout=5) == 0
                assert done.exists(), 'independent workspaces blocked each other'
        finally:
            release.touch()
            assert first.wait(timeout=5) == 0
            if second is not None:
                assert second.wait(timeout=5) == 0
    pair(False)
    # A Lake artifact cache shared by separate worktrees is an exclusive resource too.
    pair(True, base / 'shared-artifact-cache')
    # A nested Frontier package can share outputs even when the TDA roots are disjoint.
    frontier_build = base / 'frontier-build'
    frontier_build.mkdir()
    for root in (a, b):
        frontier = root / 'frontier'
        (frontier / '.lake').mkdir(parents=True)
        (frontier / 'lakefile.toml').write_bytes(frontier_config)
        (frontier / '.lake/build').symlink_to(frontier_build, target_is_directory=True)
    pair(True)
    for root in (a, b):
        (root / 'frontier/.lake/build').unlink()
    frontier_packages = base / 'frontier-packages'
    frontier_packages.mkdir()
    for root in (a, b):
        project = root / 'frontier'
        (project / 'lake-manifest.json').write_text(json.dumps({'packagesDir': 'custom-packages'}))
        (project / 'custom-packages').symlink_to(frontier_packages, target_is_directory=True)
    pair(True)
    for root in (a, b):
        project = root / 'frontier'
        (project / 'custom-packages').unlink()
        (project / 'lake-manifest.json').unlink()
        assert not (project / '.lake/packages').exists()
    pair(False)
    shared_config = base / 'shared-config'
    shared_config.mkdir()
    for project_a, project_b in ((a, b), (a / 'frontier', b / 'frontier')):
        for project in (project_a, project_b):
            (project / '.lake').mkdir(exist_ok=True)
            (project / '.lake/config').symlink_to(shared_config, target_is_directory=True)
        pair(True)
        for project in (project_a, project_b):
            (project / '.lake/config').unlink()
        pair(False)
    # Checkouts whose nested project is one shared directory exclude each other.
    aliased = base / 'aliased-project'
    aliased.mkdir()
    (aliased / 'lakefile.toml').write_bytes(frontier_config)
    for root in (a, b):
        (root / 'docbuild').symlink_to(aliased, target_is_directory=True)
        subprocess.run([sys.executable, '-I', '-B', str(root / 'scripts/lib/build-resources.py'),
                        '--check-project', str(root), str(aliased)], check=True)
    pair(True)
    for root in (a, b):
        (root / 'docbuild').unlink()
    pair(False)
    # Lock discovery and the wrapper use the same nested project config policy.
    nested = a / 'frontier'
    (nested / 'lakefile.toml').unlink()
    (nested / 'lakefile.lean').touch()
    helper = [sys.executable, '-I', '-B', str(a / 'scripts/lib/build-resources.py')]
    for args in ([str(a)], ['--check-project', str(a), str(nested)]):
        rejected = subprocess.run(helper + args, capture_output=True, text=True)
        assert rejected.returncode != 0 and 'require lakefile.toml' in rejected.stderr
    (nested / 'lakefile.lean').unlink()
    (nested / 'lakefile.toml').touch()
    subprocess.run(helper + ['--check-project', str(a), str(nested)], check=True)
    manifest = nested / 'lake-manifest.json'
    for contents in ('{', '{"packages": [null]}', '{"packages": [{"type": "other"}]}'):
        manifest.write_text(contents)
        rejected = subprocess.run(helper + [str(a)], capture_output=True, text=True)
        assert rejected.returncode != 0 and str(manifest) in rejected.stderr
    manifest.unlink()
    # A workspace override file, even a dangling link, stops lock discovery.
    for project in (a, nested):
        overrides = project / '.lake/package-overrides.json'
        overrides.symlink_to(base / 'absent-overrides.json')
        rejected = subprocess.run(helper + [str(a)], capture_output=True, text=True)
        assert rejected.returncode != 0 and str(overrides) in rejected.stderr
        overrides.unlink()
    subprocess.run(helper + [str(a)], check=True, stdout=subprocess.DEVNULL)
    # Shared build target via two distinct .lake directories.
    shared = base / 'shared-build'
    shared.mkdir()
    for root in (a, b):
        (root / '.lake').mkdir(exist_ok=True)
        (root / '.lake/build').symlink_to(shared, target_is_directory=True)
    pair(True)
    for root in (a, b):
        (root / '.lake/build').unlink()
        (root / '.lake/build').mkdir()
        (root / '.lake/build/lib').symlink_to(shared, target_is_directory=True)
    pair(True)
    for root in (a, b):
        (root / '.lake/build/lib').unlink()
    # Asymmetric ancestor/descendant output targets must conflict too.
    shared_lib = shared / 'lib'
    shared_lib.mkdir()
    (a / '.lake/build/lib').symlink_to(shared_lib, target_is_directory=True)
    (b / '.lake/build').rmdir()
    (b / '.lake/build').symlink_to(shared, target_is_directory=True)
    pair(True)
    (a / '.lake/build/lib').unlink()
    (b / '.lake/build').unlink()
    (b / '.lake/build').mkdir()
    # Dangling directory symlinks still identify the future shared output path.
    missing = base / 'not-created' / 'lib'
    for root in (a, b):
        (root / '.lake/build/lib').symlink_to(missing, target_is_directory=True)
    pair(True)
    for root in (a, b):
        (root / '.lake/build/lib').unlink()
    # Shared dependency checkout, including aliased package names.
    dependency = base / 'dependency'
    dependency.mkdir()
    for root, name in ((a, 'dep-a'), (b, 'dep-b')):
        packages = root / '.lake/packages'
        packages.mkdir()
        (packages / name).symlink_to(dependency, target_is_directory=True)
    pair(True)
    # Manifest path dependencies share a target without a packages-directory symlink.
    for root, name in ((a, 'dep-a'), (b, 'dep-b')):
        (root / '.lake/packages' / name).unlink()
        (root / 'lake-manifest.json').write_text(json.dumps({
            'packages': [{'type': 'path', 'name': name, 'dir': '../dependency'}]}))
    pair(True)
    # Nondefault lakeDir values must resolve shared writable caches too.
    custom = base / 'custom-lake'
    custom.mkdir()
    for root in (a, b):
        (root / 'cache').symlink_to(custom, target_is_directory=True)
        (root / 'lake-manifest.json').write_text(json.dumps({'lakeDir': 'cache'}))
    pair(True)
    # Same workspace lock reentry; an env marker without descriptors must fail closed.
    assert run(a, 'bash -c \'. "$ROOT/scripts/lib/build-lock.sh"\'').wait(timeout=5) == 0
    forged = dict(os.environ, ROOT=str(a), LEAN_RESOURCE_LOCK_FDS='9:X:/tmp/forged.lock')
    forged.pop('LAKE_CACHE_DIR', None)
    forged.pop('LAKE_ARTIFACT_CACHE', None)
    forged.pop('LAKE_RESTORE_ARTIFACTS', None)
    assert subprocess.run(['bash', '-c', '. "$ROOT/scripts/lib/build-lock.sh"'], env=forged,
                          stderr=subprocess.DEVNULL).returncode != 0
    # Failure and interruption release descriptors; independent process can acquire again.
    assert run(a, 'exit 42').wait(timeout=5) == 42
    ready = base / 'kill-ready'
    process = run(a, f'touch "{ready}"; exec sleep 30')
    wait_file(ready, process)
    process.terminate()
    process.wait(timeout=5)
    assert run(a, 'true').wait(timeout=5) == 0
print('resource lock self-tests OK (independent, shared artifact cache/build/dependency paths, nested, spoof, failure, termination)')
PY
