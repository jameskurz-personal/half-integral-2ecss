#!/usr/bin/env bash
# Runs every verifier of the paper. Needs Python 3.10 or later (standard library only).
# Choose the interpreter with, for example: PYTHON=python3.12 ./verify_all.sh
set -euo pipefail
cd "$(dirname "$0")"

if [ -z "${PYTHON:-}" ]; then
    for p in python3 python3.14 python3.13 python3.12 python3.11 python3.10; do
        if command -v "$p" >/dev/null 2>&1 &&
           "$p" -c 'import sys; sys.exit(sys.version_info < (3, 10))' 2>/dev/null; then
            PYTHON=$p
            break
        fi
    done
fi
if [ -z "${PYTHON:-}" ] || ! "$PYTHON" -c 'import sys; sys.exit(sys.version_info < (3, 10))'; then
    echo "ERROR: Python 3.10 or later is required" >&2
    exit 1
fi
echo "Using $("$PYTHON" --version)"

if command -v sha256sum >/dev/null 2>&1; then sha256sum --quiet -c SHA256SUMS
else shasum -a 256 --quiet -c SHA256SUMS; fi
echo "Checksums match"

export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
cd verifiers
for script in verify_126_85 check_thm1 check_thm2_constants thm2_sampler check_cubic_census \
              check_atom_laws check_atom_classes check_rings check_small check_extreme_points; do
    echo
    echo "== $script"
    "$PYTHON" "$script.py"
done
echo
echo "ALL CHECKS PASSED"
