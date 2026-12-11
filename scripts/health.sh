#!/usr/bin/env bash
# Health gate for timepiece — one command, one exit code over the repo's
# EXISTING checks. Pattern adapted from `ax`'s `/healthz` endpoint
# (../ax, Apache-2.0): plain, dependency-free, healthy ⇔ exit 0.
#
# Severity model (cf. verify-invariants' [gap] discipline):
#   [pass] no findings
#   [warn] reported but does not fail (no check currently emits one)
#   [FAIL] any finding — the split-wave and doc-drift baselines were cleared
#          on 2026-12-11, so there is no allowance left to absorb a regression
#
# Checks (NO Lean compilation, no `lake build`):
#   1. doc index freshness    scripts/doc_index.py --check
#   2. import-component gate  scripts/import_components.py BookProof --check
#   3. GitBook citation drift scripts/check-gitbook-drift   (skips w/o ../test)
#
# Usage:  bash scripts/health.sh        (from repo root)
set -u
repo_root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$repo_root" || exit 1

PASSED=0; WARNED=0; FAILED=0; GAPS=0
HARD_RE='cone of the roots differs|MISSING TARGET|collides with a part|not a module of|straddles'

report() {  # $1=verdict $2=name
    local verdict="$1" name="$2"
    case "$verdict" in
        pass) echo "[pass] $name"; PASSED=$((PASSED+1)) ;;
        warn) echo "[warn] $name"; WARNED=$((WARNED+1)) ;;
        gap)  echo "[gap]  $name"; GAPS=$((GAPS+1)) ;;
        fail) echo "[FAIL] $name"; FAILED=$((FAILED+1)) ;;
    esac
}

# --- 1. doc index freshness -----------------------------------------------
# DOC_INDEX.md and state/doc_index.json are generated and untracked (.gitignore),
# so a fresh clone has no copy to compare against: render first, then check.
if [[ ! -f DOC_INDEX.md || ! -f state/doc_index.json ]]; then
    python3 scripts/doc_index.py >/dev/null 2>&1 || true
fi
if OUT=$(python3 scripts/doc_index.py --check 2>&1) && [[ $? -eq 0 ]]; then
    report pass "doc index fresh ($(echo "$OUT" | grep -o '[0-9]* docs' || true))"
else
    report fail "doc index fresh"
    echo "$OUT" | sed -n '1,4p' | sed 's/^/       /'
fi

# --- 2. import-component gate --------------------------------------------
IMP=$(python3 scripts/import_components.py BookProof --check 2>&1)
hard=$(echo "$IMP" | grep -cE "$HARD_RE")
nname=$(echo "$IMP" | grep -c "MISSING NAME")
nroot=$(echo "$IMP" | grep -c "not listed")
if [[ "$hard" -gt 0 ]]; then
    report fail "import components gate — $hard HARD structural error(s)"
    echo "$IMP" | grep -E "$HARD_RE" | sed -n '1,8p' | sed 's/^/       /'
elif [[ "$nname" -gt 0 || "$nroot" -gt 0 ]]; then
    report fail "import components gate — $nname unnamed comp(s), $nroot stale root(s)"
    echo "$IMP" | grep -E "MISSING NAME|not listed" | sed -n '1,8p' | sed 's/^/       /'
else
    report pass "import components gate"
fi

# --- 3. GitBook citation drift -------------------------------------------
if [[ ! -d "../test" ]]; then
    report gap "../test GitBook not present — drift check skipped"
else
    DRIFT=$(bash scripts/check-gitbook-drift 2>&1)
    lmiss=$(echo "$DRIFT" | grep -c "\[MISS lean\]")
    rmiss=$(echo "$DRIFT" | grep -c "\[MISS rust\]")
    if [[ "$lmiss" -eq 0 && "$rmiss" -eq 0 ]]; then
        report pass "gitbook citation drift — 0 misses"
    else
        report fail "gitbook citation drift — $lmiss lean, $rmiss rust uncited citation(s)"
        echo "$DRIFT" | grep "MISS" | sed -n '1,8p' | sed 's/^/       /'
    fi
fi

echo "— health: $PASSED pass, $WARNED warn, $GAPS gap, $FAILED fail —"
[[ $FAILED -eq 0 ]] || exit 1
exit 0
