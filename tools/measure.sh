#!/bin/sh
# Exports a circuit laid out for the reference prover, and has that
# prover prove and verify it: the time printed is the best of REPS, on this machine. For
# development and review; CI asserts no time.
#
#   tools/measure.sh WORKERS REPS KIND ARGS...
#
# KIND and ARGS are those of `lake exe export-circuit` for the transaction, and of
# `lake exe export-bench` (`Bench/Circuits.lean`) for any other, without the directory:
#   tools/measure.sh 6 9 transaction-without-spend-authority 16
#   tools/measure.sh 1 9 signatures 20
#   tools/measure.sh 1 9 nested 30
# The reference refuses a circuit of fewer than 4,096 copy checks, and one that does not fit
# its domain of 2^21 words. Run tools/reference-prove/setup.sh once first.
set -eu
cd "$(dirname "$0")/.."
workers=$1 reps=$2 kind=$3
shift 3
out=$(mktemp -d)
export EPOCH_EXPORT_FOR_PROVER=1
transaction=transaction-without-spend-authority
exporter=export-bench
[ "$kind" = "$transaction" ] && exporter=export-circuit
lake exe "$exporter" "$kind" "$out/circuit" "$@" | tail -1
# Another circuit their prover takes, which must be refused under this one's digest.
other=2
[ "$kind" = "$transaction" ] && [ "$1" = 2 ] && other=4
lake exe export-circuit "$transaction" "$out/other" "$other" > /dev/null
stem=$(ls "$out"/circuit/*.vk | sed 's/\.vk$//')
lake exe pack-iwk1 "$stem" "$out/other/$transaction" > /dev/null
prove=tools/reference-prove/target/release/reference-prove
# Cargo's progress is hidden, and its output shown if the build fails.
(cd tools/reference-prove && cargo build --release --locked 2> "$out/build.log") || {
  cat "$out/build.log" >&2
  exit 1
}
# shellcheck disable=SC2046
"$prove" "$stem" $("$prove" digests "$stem") "$out/other/$transaction" "$workers" "$reps"
rm -r "$out"
