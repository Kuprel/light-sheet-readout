#!/bin/sh
# Run from any directory after the first 'lake exe cache get'.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build LightSheet
report=$(mktemp)
trap 'rm -f "$report"' EXIT
if ! lake env lean Audit.lean >"$report"; then
    cat "$report"
    exit 1
fi
cat "$report"
# Each declaration listed in Audit.lean must have the standard Lean dependencies.
awk '
    NR == FNR {
        if ($1 == "#print" && $2 == "axioms") expected[$3] = 1
        next
    }
    /depends on axioms:/ && /\[propext, Classical.choice, Quot.sound\]$/ {
        name = substr($1, 2, length($1)-2)
        if (name in expected) seen[name] = 1
    }
    END {
        if (!("LightSheet.noisy_readout" in expected)) exit 1
        for (name in expected) {
            if (!(name in seen)) {
                print "Unexpected or missing axiom report for " name > "/dev/stderr"
                bad = 1
            }
            count++
        }
        if (bad) exit 1
        print count " dependency checks passed."
    }
' Audit.lean "$report"
lake env leanchecker -v LightSheet
echo 'LightSheet kernel replay passed.'
