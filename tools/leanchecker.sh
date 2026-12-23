#!/usr/bin/env bash
# Re-checks each module of this repository with leanchecker, one process a module.
#
# `lake env leanchecker` with no module checks every compiled module in one process, replaying
# them in parallel, and with Lean v4.36.0 that process now and then crashes (a segfault, exit
# 139) on these modules; one process a module has not. It would also check the compiled files
# a build keeps of modules since deleted or renamed, which no longer fit the others. So each
# module with a source file is checked in a process of its own, several at a time. `Statements`,
# which states each theorem with `sorry` and is built only for the statement checks, is left to
# those. Run from the repository's root, after `lake build` and the executables' builds, which
# build `Main`.
set -euo pipefail
jobs=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)
git ls-files 'Epoch/*.lean' 'Main/*.lean' 'Bench/*.lean' \
  | sed 's/\.lean$//; s,/,.,g' \
  | xargs -P "$jobs" -I{} sh -c 'lake env leanchecker "{}" || { echo "leanchecker failed on {}" >&2; exit 255; }'
