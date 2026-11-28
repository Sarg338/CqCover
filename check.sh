#!/bin/bash
# The test that decides whether the formalization is complete.  Run from Git Bash in this folder:
#     bash check.sh
# It passes only if ALL of the following hold:
#   1. CqCover/Spec.lean is byte-identical to the audited version (SHA-256 in SPEC.sha256);
#   2. the whole project builds without errors;
#   3. no file contains `sorry`, `admit`, an `axiom` declaration, `native_decide` or `implemented_by`;
#   4. `#print axioms` of the final theorem lists exactly propext, Classical.choice, Quot.sound.
export PATH="$HOME/.elan/bin:/usr/bin:$PATH"
cd "$(dirname "$0")"
fail=0
if [ -f SPEC.sha256 ]; then
  if [ "$(sha256sum CqCover/Spec.lean | cut -d' ' -f1)" = "$(cut -d' ' -f1 SPEC.sha256)" ]; then echo "1. spec unchanged: ok"
  else echo "1. SPEC CHANGED since the audit"; fail=1; fi
else echo "1. spec NOT LOCKED yet (no SPEC.sha256)"; fail=1; fi
# At most CHECK_JOBS compilers at a time (default 2).  On Windows every compiler that imports Mathlib
# commits about 7 to 8 GB of virtual memory (CqCover/HCert.lean about 10 GB).  With more compilers
# than the machine's commit limit allows, Lean reports "failed to read file ...olean" for prebuilt
# Mathlib files and Windows logs "low virtual memory condition" (System log, event 2004): seen on
# 28 Nov 2026 on a 48 GB machine with a 4 GB page file, with 4 and more compilers at once.
# With memory to spare:  CHECK_JOBS=6 bash check.sh
jobs=${CHECK_JOBS:-2}
out=$(LEAN_NUM_THREADS=$jobs lake build 2>&1 | grep -v "module system")
if echo "$out" | grep -q "Build completed successfully"; then echo "2. build: ok ($jobs jobs at a time)"
else
  echo "2. BUILD FAILED"; echo "$out" | grep "error" | cut -c1-240 | head -20; echo "$out" | tail -8; fail=1
  if echo "$out" | grep -q "failed to read file"; then echo "   (\"failed to read file\" is the machine running out of virtual memory, not a proof error: lower CHECK_JOBS)"; fi
fi
# the files that the root file CqCover.lean imports, directly or through other files
list=$(grep -oE "^import CqCover\.[A-Za-z0-9_]+" CqCover.lean | sed "s/import CqCover\.//" | tr "\n" " ")
changed=1
while [ $changed = 1 ]; do
  changed=0
  for mod in $list; do
    for dep in $(grep -oE "^import CqCover\.[A-Za-z0-9_]+" "CqCover/$mod.lean" | sed "s/import CqCover\.//"); do
      case " $list " in *" $dep "*) ;; *) list="$list $dep"; changed=1;; esac
    done
  done
done
files=""
for mod in $list; do files="$files CqCover/$mod.lean"; done
echo "   files in the proof: $(echo $list | wc -w)"
bad=$(grep -n -E "\bsorry\b|\badmit\b|^\s*axiom\b|native_decide|implemented_by" $files | grep -v "CqCover/Spec.lean")
n=$(echo "$out" | grep -c "declaration uses .sorry.")
if [ -z "$bad" ] && [ "$n" = "0" ]; then echo "3. no sorry / axiom / native_decide: ok"
else echo "3. INCOMPLETE: $n declarations use sorry"; echo "$bad" | head -20; fail=1; fi
for thm in $(grep -oE "^#print axioms CqCover\.[A-Za-z0-9_]+" CqCover/Audit.lean | sed "s/.*CqCover\.//"); do
  ax=$(echo "$out" | grep "CqCover.$thm' depends on axioms" | sed "s/.*depends on axioms: //" | tr -d ' ' | sort -u)
  echo "4. axioms of $thm: ${ax:-not printed}"
  if [ "$ax" != "[propext,Classical.choice,Quot.sound]" ]; then echo "   NOT the three standard axioms"; fail=1; fi
done
if [ $fail = 0 ]; then echo "RESULT: COMPLETE"; else echo "RESULT: NOT COMPLETE"; fi
exit $fail
