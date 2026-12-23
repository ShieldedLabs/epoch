#!/bin/sh
# Exports a circuit of `Bench/Circuits.lean` laid out for the reference prover, and has that
# prover prove and verify it: the time printed is the best of REPS, on this machine. For
# development and review; CI asserts no time.
#
#   tools/measure.sh WORKERS REPS KIND ARGS...
#
# KIND and ARGS are those of `lake exe export-bench`, without its directory, for example
#   tools/measure.sh 1 9 signatures 20
#   tools/measure.sh 6 9 mix 421 16 32 16
#   tools/measure.sh 1 9 nested 30
# The reference refuses a circuit of fewer than 4,096 copy checks, and one that does not fit
# its domain of 2^21 words. Run tools/reference-prove/setup.sh once first.
set -eu
cd "$(dirname "$0")/.."
workers=$1 reps=$2 kind=$3
shift 3
out=$(mktemp -d)
export EPOCH_EXPORT_FOR_PROVER=1
lake exe export-bench "$kind" "$out/circuit" "$@" | tail -1
# Another circuit their prover takes, which must be refused under this one's digest.
lake exe export-circuit merkle "$out/other" 599 > /dev/null
stem=$(ls "$out"/circuit/*.vk | sed 's/\.vk$//')
lake exe pack-iwk1 "$stem" "$out/other/merkle" > /dev/null
prove=tools/reference-prove/target/release/reference-prove
# Cargo's progress is hidden, and its output shown if the build fails.
(cd tools/reference-prove && cargo build --release --locked 2> "$out/build.log") || {
  cat "$out/build.log" >&2
  exit 1
}
# shellcheck disable=SC2046
"$prove" "$stem" $("$prove" digests "$stem") "$out/other/merkle" "$workers" "$reps"
rm -r "$out"
