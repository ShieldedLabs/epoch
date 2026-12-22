#!/bin/sh
# Fetches the reference prover at the revision `tools/reference-witness` pins, into
# `reference/`, and applies `any-circuit.patch`: a constructor that takes a circuit other than
# the one the prover is pinned to, and the removal of the verifier's check that a proof's length
# is that circuit's modulo 32, which a proof of another circuit does not pass.
set -eu
cd "$(dirname "$0")"
REV=880124a823523109198f9ec3afd836c022ec997c
if [ ! -d reference/.git ]; then
  git init -q reference
  git -C reference remote add origin https://github.com/ShieldedLabs/epoch-joinsplit
fi
git -C reference fetch -q --depth 1 origin "$REV"
git -C reference checkout -q -f FETCH_HEAD
git -C reference apply ../any-circuit.patch
