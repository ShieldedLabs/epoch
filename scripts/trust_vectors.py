#!/usr/bin/env python3
"""Public test vectors and constants for the specification, from pinned sources.

    python3 -I scripts/trust_vectors.py fetch DIR      download the sources into DIR
    python3 -I scripts/trust_vectors.py constants DIR  compare Epoch/Spec/Orchard.lean with them
    python3 -I scripts/trust_vectors.py generate DIR   write the vector tests in Epoch/Tests

Every source is a file of a public repository at a fixed commit (or the RFC), with its SHA-256
recorded here; a file that does not hash to it is refused. Nothing downloaded is executed.
`constants` prints one line per group of constants and exits with status 1 on any difference;
`scripts/orchard_constants.txt` is its recorded output. `generate` copies vectors into Lean
files as published; it checks nothing about the specification, which is the Lean files' job.
"""

import argparse
import hashlib
import io
import json
import re
import sys
import tarfile
import urllib.request
from pathlib import Path

ZCASH_TEST_VECTORS = "6a879331667069e13b206aef42d8713fc9011ecf"
BLAKE3 = "3d2992d47ca48a023da9f20dd458d1dadc3ab895"
BLAKE2 = "ed1974ea83433eba7b2d95c5dcd9ac33cb847913"
ORCHARD = "c7d0bf3c6ca88fd1e1c82b2c8fa4043c13389bcc"
SINSEMILLA = "206f7a960c55222a138a85447f1ddc666822cac0"

RAW = "https://raw.githubusercontent.com/"
VECTORS = RAW + "zcash/zcash-test-vectors/" + ZCASH_TEST_VECTORS + "/test-vectors/json/"
CONSTANTS = RAW + "zcash/orchard/" + ORCHARD + "/src/constants/"

# Local name, URL, SHA-256.
SOURCES = [
    ("rfc7693.txt", "https://www.rfc-editor.org/rfc/rfc7693.txt",
     "c943754888364fe29bbd0bb3c71c6658ef392371497eaa4a9d9dde015b0721e5"),
    ("blake2-kat.json", RAW + "BLAKE2/BLAKE2/" + BLAKE2 + "/testvectors/blake2-kat.json",
     "5031ac14800798ae15cee79c04d65e326a575f2c968c7e2846a79bd07a1c0e61"),
    ("test_vectors.json", RAW + "BLAKE3-team/BLAKE3/" + BLAKE3 + "/test_vectors/test_vectors.json",
     "dcb91ea8accc77e6d6e632af7cdc1a99a9f3ae78cf648da595c7d064db32f624"),
    ("orchard_poseidon.json", VECTORS + "orchard_poseidon.json",
     "092f21aa92108b92ccd4cb8a00ca1adf50426f601a62794dcdb656787725a0ad"),
    ("orchard_poseidon_hash.json", VECTORS + "orchard_poseidon_hash.json",
     "44cba5fb061241ea8571014866746eb5316298d1fbe004f68213cdc33b29dd04"),
    ("orchard_sinsemilla.json", VECTORS + "orchard_sinsemilla.json",
     "34dc01f5e7a7608e04cbc23d8e630d0439f046a79f63330bd2a1ebf9345641bb"),
    ("orchard_generators.json", VECTORS + "orchard_generators.json",
     "5662b4999e9ff25c75743835140484b6fd53c1bafed6e1d6d551e8cd649e0507"),
    ("orchard_empty_roots.json", VECTORS + "orchard_empty_roots.json",
     "ffd2d2d65c213877d906481e7b365c0231bcccf5a373bbb431367d17a3e9741c"),
    ("orchard_key_components.json", VECTORS + "orchard_key_components.json",
     "e0e16476b2ac55f1836c27860b04646075e3a55f58de5301925c9cf263550e3d"),
    ("spend_auth_g.rs", CONSTANTS + "fixed_bases/spend_auth_g.rs",
     "e964a715b814c827f6088af3a14a71dc189a62c4a74e527750939e0d35268592"),
    ("nullifier_k.rs", CONSTANTS + "fixed_bases/nullifier_k.rs",
     "123ac9ac6a602d4c8a97786df3a0213d4a5c1fb86fea4c24eaa83bab55fb3e07"),
    ("commit_ivk_r.rs", CONSTANTS + "fixed_bases/commit_ivk_r.rs",
     "97432a3c56aa1070ed9880fc07dae954abe834258390b113cd11952bb26f6970"),
    ("note_commit_r.rs", CONSTANTS + "fixed_bases/note_commit_r.rs",
     "dd1bf9303c3b1f885116da8b014f2d7d540312463b0eaa120ffb50d3d8c410a8"),
    ("sinsemilla.rs", CONSTANTS + "sinsemilla.rs",
     "fc16c2e185abf2dd0be1f0d672d1548f4c8a341e4703528b2cde871085788b4f"),
    ("sinsemilla_s.rs", RAW + "zcash/sinsemilla/" + SINSEMILLA + "/src/sinsemilla_s.rs",
     "83acf3ef40537205f086fe6d9b60026a95ccdaed63f22320bbfbea0738e449f0"),
    ("sinsemilla-0.1.0.crate", "https://static.crates.io/crates/sinsemilla/sinsemilla-0.1.0.crate",
     "3d268ae0ea06faafe1662e9967cd4f9022014f5eeb798e0c302c876df8b7af9c"),
]


def fetch(directory):
    directory.mkdir(parents=True, exist_ok=True)
    for name, url, digest in SOURCES:
        with urllib.request.urlopen(url, timeout=60) as response:
            data = response.read()
        if hashlib.sha256(data).hexdigest() != digest:
            sys.exit(f"{name}: SHA-256 differs from the recorded one")
        (directory / name).write_bytes(data)
        print(f"{name}: {len(data)} bytes")


def load(directory, name):
    digest = {source[0]: source[2] for source in SOURCES}[name]
    data = (directory / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        sys.exit(f"{name}: SHA-256 differs from the recorded one")
    return data


def rows(directory, name):
    """The vectors of a zcash-test-vectors file: its rows after the two of comments."""
    return json.loads(load(directory, name))[2:]


# The Pallas curve, y^2 = x^3 + 5, for the constants' checks and for the two kinds of point
# the published vectors leave out (see `generate`).

P = 2**254 + 45560315531419706090280762371685220353
R = 2**254 + 45560315531506369815346746415080538113


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    (x, y), (u, v) = a, b
    if x == u and (y + v) % P == 0:
        return None
    slope = 3 * x * x * pow(2 * y, -1, P) if x == u else (v - y) * pow(u - x, -1, P)
    s = (slope * slope - x - u) % P
    return (s, (slope * (x - s) - y) % P)


def multiple(a, n):
    total = None
    for bit in bin(n)[2:]:
        total = add(total, total)
        if bit == "1":
            total = add(total, a)
    return total


def on_curve(a):
    return (a[1] * a[1] - a[0] ** 3 - 5) % P == 0


def square_root(n):
    """A square root modulo P, by Tonelli and Shanks; None if there is none."""
    if pow(n, (P - 1) // 2, P) != 1:
        return None
    odd, twos = P - 1, 0
    while odd % 2 == 0:
        odd, twos = odd // 2, twos + 1
    c = pow(5, odd, P)  # 5 is not a square modulo P
    root, t = pow(n, (odd + 1) // 2, P), pow(n, odd, P)
    while t != 1:
        i, power = 0, t
        while power != 1:
            i, power = i + 1, power * power % P
        b = pow(c, 2 ** (twos - i - 1), P)
        root, t, c, twos = root * b % P, t * b * b % P, b * b % P, i
    return root


def number(text):
    return int.from_bytes(bytes.fromhex(text), "little")


def compress(a):
    return (a[0] + 2**255 * (a[1] % 2)).to_bytes(32, "little").hex()


def decompress(text):
    n = number(text)
    x, odd = n % 2**255, n >> 255
    y = square_root((x**3 + 5) % P)
    return (x, y if y % 2 == odd else P - y)


# The constants.

def byte_pair(text, name):
    """A constant `name: ([u8; 32], [u8; 32])` of a Rust source, as a point."""
    bytes32 = r"\[([^\]]*)\],\s*"
    found = re.search(
        r"pub const " + name + r": \(\[u8; 32\], \[u8; 32\]\) = \(\s*" + bytes32 + bytes32, text)
    return tuple(int.from_bytes(bytes(int(b) for b in part.replace(",", " ").split()), "little")
                 for part in found.groups())


def sinsemilla_generators(directory):
    """`SINSEMILLA_S` of the sinsemilla crate: 1024 points, each coordinate four 64-bit limbs."""
    text = load(directory, "sinsemilla_s.rs").decode()
    archive = tarfile.open(fileobj=io.BytesIO(load(directory, "sinsemilla-0.1.0.crate")))
    if archive.extractfile("sinsemilla-0.1.0/src/sinsemilla_s.rs").read().decode() != text:
        sys.exit("sinsemilla_s.rs: the crate's file differs from the repository's")
    values = []
    for limbs in re.findall(r"from_raw\(\[([^\]]*)\]\)", text):
        limbs = [int(limb.replace("_", ""), 16) for limb in limbs.replace(",", " ").split()]
        values.append(sum(limb << (64 * i) for i, limb in enumerate(limbs)))
    return list(zip(values[0::2], values[1::2]))


def public_constants(directory):
    def source(name):
        return load(directory, name).decode()
    return {
        "spendGenerator": byte_pair(source("spend_auth_g.rs"), "GENERATOR"),
        "nullifierGenerator": byte_pair(source("nullifier_k.rs"), "GENERATOR"),
        "ivkBlinder": byte_pair(source("commit_ivk_r.rs"), "GENERATOR"),
        "noteBlinder": byte_pair(source("note_commit_r.rs"), "GENERATOR"),
        "qIvk": byte_pair(source("sinsemilla.rs"), "Q_COMMIT_IVK_M_GENERATOR"),
        "qNote": byte_pair(source("sinsemilla.rs"), "Q_NOTE_COMMITMENT_M_GENERATOR"),
    }


def lean_constants(path):
    """The points of `Epoch/Spec/Orchard.lean`: the generators, in the order `generators`
    appends its 32 lists, and the six named points of `parameters`."""
    text = path.read_text()
    pair = r"\(\s*0x([0-9a-f]+),\s*0x([0-9a-f]+)\)"
    lists = {}
    for found in re.finditer(r"def (generators\d+) : List \(Nat × Nat\) := \[(.*?)\]", text, re.S):
        lists[found.group(1)] = [(int(x, 16), int(y, 16))
                                 for x, y in re.findall(pair, found.group(2))]
    order = re.search(r"def generators : Array \(Nat × Nat\) :=\s*\((.*?)\)\.toArray", text, re.S)
    generators = [point for name in order.group(1).replace("++", " ").split()
                  for point in lists[name]]
    named = {name: (int(x, 16), int(y, 16))
             for name, x, y in re.findall(r"(\w+) := affine\s*" + pair, text)}
    return generators, named


def constants(directory, root):
    generators, named = lean_constants(root / "Epoch/Spec/Orchard.lean")
    public = public_constants(directory)
    published = sinsemilla_generators(directory)
    failures = 0

    def show(point):
        return f"({point[0]:#x}, {point[1]:#x})" if point else "none"
    print(f"zcash/orchard {ORCHARD}:\n  src/constants/sinsemilla.rs, and "
          "{spend_auth_g,nullifier_k,commit_ivk_r,note_commit_r}.rs\n"
          "  of src/constants/fixed_bases")
    print(f"zcash/sinsemilla {SINSEMILLA} (v0.1.0):\n  src/sinsemilla_s.rs, the same file as "
          "in the crate sinsemilla 0.1.0")
    print(f"zcash/zcash-test-vectors {ZCASH_TEST_VECTORS}:\n"
          "  test-vectors/json/orchard_generators.json")

    def report(label, count, differences):
        nonlocal failures
        failures += len(differences)
        print(f"{label}: {count} compared, {len(differences)} differ")
        for difference in differences:
            print(f"  {difference}")

    report("fixed points and start points, both coordinates, with zcash/orchard",
           2 * len(public),
           [f"{name}: {show(named.get(name))} here, {show(public[name])} there"
            for name in public if named.get(name) != public[name]])
    report("names of `parameters` with zcash/orchard", len(named),
           sorted(set(named) ^ set(public)))
    report("Sinsemilla generators, number, with the sinsemilla crate", 1,
           [f"{len(generators)} here, {len(published)} there"]
           if len(generators) != len(published) or len(published) != 1024 else [])
    report("Sinsemilla generators, both coordinates, with the sinsemilla crate",
           2 * len(published),
           [f"generator {i}: {show(ours)} here, {show(theirs)} there"
            for i, (ours, theirs) in enumerate(zip(generators, published)) if ours != theirs])
    points = list(named.values()) + generators
    report("coordinates below the field's prime", 2 * len(points),
           [show(point) for point in points if not (point[0] < P and point[1] < P)])
    report("points on the curve", len(points),
           [show(point) for point in points if not on_curve(point)])
    names = "skb, nkb, vcvb, vcrb, cmb, cmq, ivkb, ivkq, mcq".split(", ")
    encodings = dict(zip(names, rows(directory, "orchard_generators.json")[0]))
    pairs = {"skb": "spendGenerator", "nkb": "nullifierGenerator", "cmb": "noteBlinder",
             "cmq": "qNote", "ivkb": "ivkBlinder", "ivkq": "qIvk"}
    report("fixed points and start points, encodings, with zcash-test-vectors", len(pairs),
           [f"{name}: {compress(named[name])} here, {encodings[theirs]} there"
            for theirs, name in pairs.items() if compress(named[name]) != encodings[theirs]])
    print("no difference" if failures == 0 else f"{failures} DIFFERENCES")
    return failures


# The vector tests.

def literal(text, indent, width=64):
    """A Lean string literal for `text`, as several appended literals if it is long."""
    parts = [text[i:i + width] for i in range(0, len(text), width)] or [""]
    if len(parts) == 1:
        return f'"{text}"'
    joiner = " ++\n" + " " * indent
    return "(" + joiner.join(f'"{part}"' for part in parts) + ")"


def pair_literal(point, indent):
    return f"(0x{point[0]:x},\n{' ' * indent}0x{point[1]:x})"


def at_commit(repository, commit):
    return f"{repository} at commit\n  `{commit}`"


GENERATED = """Generated by `scripts/trust_vectors.py generate`, which copies the vectors as
published: change that, not this file."""


def blake2b_file(directory):
    rfc = load(directory, "rfc7693.txt").decode()
    found = re.search(r'BLAKE2b-512\("abc"\) = ((?:[0-9A-F]{2}\s+){64})', rfc)
    abc = "".join(found.group(1).split()).lower()
    kat = [case for case in json.loads(load(directory, "blake2-kat.json"))
           if case["hash"] == "blake2b" and case["key"] == ""]
    out = [f'''import Epoch.Spec.Blake2b
import Epoch.Tests.Blake3Vectors

/-!
# BLAKE2b test vectors

`Blake2b.hash512` against published vectors, by compiled evaluation: these are tests of the
specification, not proofs.

* RFC 7693, appendix A (`https://www.rfc-editor.org/rfc/rfc7693.txt`): BLAKE2b-512 of `"abc"`.
* `testvectors/blake2-kat.json` of {at_commit("BLAKE2/BLAKE2", BLAKE2)}:
  the unkeyed `blake2b` cases, where the input of length `n` is the bytes `0` to `n - 1`. Those
  taken are the lengths at the ends of a block of 128 bytes and of a second block.
* `test-vectors/json/orchard_key_components.json` of
  {at_commit("zcash/zcash-test-vectors", ZCASH_TEST_VECTORS)}:
  Orchard's `dk` and `ovk` are the two halves of `PRF^expand` under `rivk` of the byte `0x82`,
  `ak` and `nk`: a whole personalized output for a published input, of one block.

Neither set has a personalized hash of more than one block.

{GENERATED}
-/

namespace Blake2b.Vectors

open Blake3.Vectors (hex)

/-- The personalization of zero bytes, which is none. -/
def unpersonalized : Vector Byte 16 := Vector.replicate 16 0

/-- The personalization `Zcash_ExpandSeed`. -/
def expandSeed : Vector Byte 16 :=
  ⟨("Zcash_ExpandSeed".toList.map fun c => BitVec.ofNat 8 c.toNat).toArray, by decide⟩

/-- Test input of `len` bytes: `0` to `len - 1`. -/
def input (len : Nat) : List Byte := (List.range len).map (BitVec.ofNat 8)

/-! ## RFC 7693 -/

#guard (hash512 unpersonalized (hex "616263")).toList ==
    hex {literal(abc, 8)}

/-! ## The BLAKE2 team's unkeyed vectors -/
''']
    for length in [0, 1, 64, 127, 128, 129, 255]:
        case = kat[length]
        assert bytes.fromhex(case["in"]) == bytes(range(length))
        out.append(f'''
#guard (hash512 unpersonalized (input {length})).toList ==
    hex {literal(case["out"], 8)}
''')
    out.append('''
/-! ## `PRF^expand` in Orchard's key components

Each is `rivk`, then `ak` and `nk`, then `dk` and `ovk`. -/
''')
    for row in rows(directory, "orchard_key_components.json"):
        ak, nk, rivk, ovk, dk = row[2], row[3], row[4], row[6], row[7]
        message = bytes.fromhex(rivk) + b"\x82" + bytes.fromhex(ak + nk)
        assert hashlib.blake2b(message, person=b"Zcash_ExpandSeed").hexdigest() == dk + ovk
        out.append(f'''
#guard (hash512 expandSeed
      (hex "{rivk}" ++ 0x82#8 ::
        hex {literal(ak + nk, 10)})).toList ==
    hex {literal(dk + ovk, 8)}
''')
    out.append("\nend Blake2b.Vectors\n")
    return "".join(out)


def blake3_file(directory):
    data = json.loads(load(directory, "test_vectors.json"))
    out = [f'''import Epoch.Tests.Blake3Vectors

/-!
# BLAKE3 `derive_key` test vectors

`Blake3.deriveKey`, and with it `contextKey`, against every `derive_key` case of
`test_vectors/test_vectors.json` of {at_commit("BLAKE3-team/BLAKE3", BLAKE3)}:
the first 32 bytes of each published output, for the published context and the inputs of
`Blake3Vectors.lean`. These are tests of the specification, run by compiled evaluation, not
proofs.

{GENERATED}
-/

namespace Blake3.Vectors

/-- The test context. -/
def context : List Byte :=
  "{data["context_string"]}".toList.map fun c =>
    BitVec.ofNat 8 c.toNat
''']
    for case in data["cases"]:
        out.append(f'''
#guard (deriveKey context (input {case["input_len"]})).toList ==
    hex "{case["derive_key"][:64]}"
''')
    out.append("\nend Blake3.Vectors\n")
    return "".join(out)


def poseidon_file(directory):
    path = "test-vectors/json/"
    out = [f'''import Epoch.Spec.RecoveryJoinSplit
import Epoch.Tests.Blake3Vectors

/-!
# Poseidon test vectors

`Poseidon.permute` and `Poseidon.hash` against every vector of
`{path}orchard_poseidon.json` (the permutation) and
`{path}orchard_poseidon_hash.json` (the hash of two elements) of
{at_commit("zcash/zcash-test-vectors", ZCASH_TEST_VECTORS)}.
A field element is published as its 32 little-endian bytes.

The hash's vectors are checked by Lean's kernel, and there the elements are written as the
numbers their bytes stand for; the permutation's are tests by compiled evaluation, on the bytes
as published.

{GENERATED}
-/

namespace Poseidon.Vectors

open Pallas
open Blake3.Vectors (hex)

/-- The number with little-endian bytes the hex string `s`. -/
def number (s : String) : Nat := RecoveryJoinSplit.ofLittleEndian (hex s)

/-- The permutation takes the three elements `initial` to the three elements `final`. -/
def permutes (initial final : List String) : Bool :=
  match initial.map fun s => field (number s) with
  | [a, b, c] => (permute #v[a, b, c]).toList.map Fin.val == final.map number
  | _ => false

/-! ## The permutation -/
''']
    for initial, final in rows(directory, "orchard_poseidon.json"):
        def strings(elements):
            return "[" + ",\n     ".join(f'"{e}"' for e in elements) + "]"
        out.append(f'''
#guard permutes
    {strings(initial)}
    {strings(final)}
''')
    out.append("\n/-! ## The hash -/\n")
    for (a, b), result in rows(directory, "orchard_poseidon_hash.json"):
        out.append(f'''
example : (hash (field 0x{number(a):x})
    (field 0x{number(b):x})).val =
    0x{number(result):x} := by decide +kernel
''')
    out.append("\nend Poseidon.Vectors\n")
    return "".join(out)


def digits(bits):
    return [sum(bit << i for i, bit in enumerate(bits[j:j + 10])) for j in range(0, len(bits), 10)]


def start_point(point, bits, generators):
    """The point a Sinsemilla hash of `bits` must start from to reach `point`: each digit's
    step `a ↦ (a + S) + a` undone, last digit first, by halving `a - S`."""
    half = (R + 1) // 2
    for digit in reversed(digits(bits)):
        s = generators[digit]
        point = multiple(add(point, (s[0], P - s[1])), half)
    return point


def sinsemilla_file(directory):
    path = "test-vectors/json/"
    generators = sinsemilla_generators(directory)
    merkle = byte_pair(load(directory, "sinsemilla.rs").decode(), "Q_MERKLE_CRH")
    names = "skb, nkb, vcvb, vcrb, cmb, cmq, ivkb, ivkq, mcq".split(", ")
    encodings = dict(zip(names, rows(directory, "orchard_generators.json")[0]))
    vectors = []
    for domain, message, point, x in rows(directory, "orchard_sinsemilla.json"):
        bits = list(bytes.fromhex(message)) if isinstance(message, str) else message
        assert set(bits) <= {0, 1} and number(point) % 2**255 == number(x)
        vectors.append((bytes.fromhex(domain).decode(), bits, point, x))
    starts = {}
    for domain, bits, point, _ in vectors:
        starts.setdefault(domain, start_point(decompress(point), bits, generators))
    roots = rows(directory, "orchard_empty_roots.json")[0][0]
    out = [f'''import Epoch.Spec.Orchard
import Epoch.Tests.Blake3Vectors

/-!
# Sinsemilla test vectors, and Orchard's points

`sinsemillaHash` and `Sequential.hash` with Orchard's generators (`Orchard.parameters`), by
compiled evaluation: these are tests of the specification, not proofs. All vectors are files of
`{path}` of {at_commit("zcash/zcash-test-vectors", ZCASH_TEST_VECTORS)}.

* `orchard_generators.json`: the encodings of the four fixed points and the two start points
  of `Orchard.parameters`, and of the start point of Orchard's Merkle tree hash.
* `orchard_sinsemilla.json`: {len(vectors)} hashes to a point, in two test domains, of messages
  whose last digit is short in all but two. A domain's start point is a hash to the curve of its
  name, which the specification does not define and the vectors do not give. The start points
  below are computed from each domain's first vector, by undoing its steps
  (`scripts/trust_vectors.py`, `start_point`): so each domain's first vector says nothing, and
  its others are tests, of the generators and of the steps.
* `orchard_empty_roots.json`: the roots of Orchard's empty trees of every depth, each the
  Merkle tree hash of the one before with itself: 32 hashes of 520 bits. The statement does not
  use this hash; it is here as Sinsemilla from a published start point, which is
  `Q_MERKLE_CRH` of zcash/orchard at commit `{ORCHARD}`,
  `src/constants/sinsemilla.rs`.

Orchard's key components (`OrchardKeyVectors.lean`) test the two hashes the statement uses.

{GENERATED}
-/

namespace RecoveryJoinSplit.Orchard.Vectors

open Pallas
open Blake3.Vectors (hex)

/-- The bits of a string of `0` and `1`. -/
def bitString (s : String) : List Bool := s.toList.map (· == '1')

/-- The hash of `message` from `start` is the point with encoding `point` and `x` with bytes
`x`, by complete addition and step by step. -/
def hashes (start : Point) (message point x : String) : Bool :=
  let reached := sinsemillaHash parameters start (bitString message)
  (encode reached).toList == hex point &&
    (littleEndian 32 (extract reached).val).toList == hex x &&
    Sequential.hash parameters start (bitString message) == some reached

/-! ## Orchard's points -/

#guard (encode parameters.spendGenerator).toList ==
    hex "{encodings["skb"]}"
#guard (encode parameters.nullifierGenerator).toList ==
    hex "{encodings["nkb"]}"
#guard (encode parameters.ivkBlinder).toList ==
    hex "{encodings["ivkb"]}"
#guard (encode parameters.noteBlinder).toList ==
    hex "{encodings["cmb"]}"
#guard (encode parameters.qIvk).toList ==
    hex "{encodings["ivkq"]}"
#guard (encode parameters.qNote).toList ==
    hex "{encodings["cmq"]}"

/-! ## The test domains -/
''']
    for domain, start in starts.items():
        name = "longerStart" if domain.endswith("longer") else "testStart"
        out.append(f'''
/-- The start point of the domain `{domain}`, from its first vector. -/
def {name} : Point := affine
  {pair_literal(start, 4)}
''')
    for domain, bits, point, x in vectors:
        name = "longerStart" if domain.endswith("longer") else "testStart"
        out.append(f'''
#guard hashes {name}
    {literal("".join(map(str, bits)), 4, 80)}
    "{point}"
    "{x}"
''')
    root_lines = ",\n  ".join(f'"{root}"' for root in roots)
    out.append(f'''
/-! ## Orchard's Merkle tree hash -/

/-- The start point of Orchard's Merkle tree hash. -/
def merkleStart : Point := affine
  {pair_literal(merkle, 4)}

#guard (encode merkleStart).toList ==
    hex "{encodings["mcq"]}"

/-- The roots of Orchard's empty trees, of depth 0 to 32. -/
def emptyRoots : Array String := #[
  {root_lines}]

/-- The Merkle tree hash of two nodes `depth` above the leaves, as its bytes: the Sinsemilla
hash of the 10 bits of `depth` and the 255 bits of each node. -/
def merkleHash (depth : Nat) (left right : String) : List Byte :=
  let node := fun s => bits (ofLittleEndian (hex s)) 255
  let message := bits depth 10 ++ node left ++ node right
  match Sequential.hash parameters merkleStart message with
  | some reached =>
    if reached = sinsemillaHash parameters merkleStart message then
      (littleEndian 32 (extract reached).val).toList
    else []
  | none => []

#guard (List.range 32).all fun depth =>
  merkleHash depth emptyRoots[depth]! emptyRoots[depth]! == hex emptyRoots[depth + 1]!

end RecoveryJoinSplit.Orchard.Vectors
''')
    return "".join(out)


def keys_file(directory):
    out = [f'''import Epoch.Tests.FastMultiple
import Epoch.Tests.Blake3Vectors

/-!
# Orchard's key components and notes

The statement's keys, note commitment and nullifier against every vector of
`test-vectors/json/orchard_key_components.json` of
{at_commit("zcash/zcash-test-vectors", ZCASH_TEST_VECTORS)},
where the statement's formulas are Orchard's.

What is evaluated is `fastKeys`, `commitmentWith` and `nullifierWith`
(`Epoch/Tests/FastMultiple.lean`): the specification's formulas with a multiple by doubling and
adding. `curve/EpochCurve/FastMultiple.lean` proves them equal to `keys`, `openNote` and
`openInput` on points of the curve; the parameters' points are proved on the curve there, and
each vector's `gd` here (`gd_onCurve`). The comparisons themselves are compiled evaluation,
not proofs.

Where the statement is Orchard, and tested (`KeyVector.agrees`):

* `ak`'s `x`, `nk`, and the external and internal incoming viewing keys, from `fastKeys`;
* the transmission key `[ivk] gd` of the default address;
* a note's commitment for a given randomness, with `psi` from `notePsi`: `commitmentWith`;
* a nullifier for a given commitment: `nullifierWith`.

Where it is not, or the vectors do not reach:

* Orchard negates `ask` where `ak`'s `y` is odd, and the statement does not. `ak`'s `x`, which
  is all the statement uses, is the same; `agrees` compares the published `ask` with the
  statement's scalar or its negative, by the parity of the statement's `ak`.
* Orchard's note randomness is `PRF^expand` of the seed with the byte `0x05` and `rho`; the
  statement's (`noteRandomness`) is with the byte `0x0b`, the note's fields, `rho` and `psi`.
  So the published commitments are compared with `commitmentWith` at Orchard's randomness, and
  `noteRandomness` has no published vector.
* The vectors' notes are of external addresses: no vector has a note under the internal key.
* `gd` is a hash to the curve of the address's diversifier, which the specification does not
  define and the vectors do not give. Each `gd` below is `[1 / ivk]` of the published
  transmission key (`scripts/trust_vectors.py`); `agrees` checks that `[ivk] gd` is that key,
  which determines `gd`.
* The two Sinsemilla hashes of each vector are also evaluated step by step
  (`Sequential.hash`), and are defined with the same value. The note's message, of 1086 bits,
  has a short last digit.
* `rivk` and the internal `rivk` are compared with `scalar (expandSeed …)` as `keys` has them
  inline, restated here.

{GENERATED}
-/

namespace RecoveryJoinSplit.Orchard.Vectors

open Pallas
open Blake3.Vectors (hex)

/-- One vector: byte strings in hex as published, the note's value, and `gd`. -/
structure KeyVector where
  sk           : String
  ask          : String
  ak           : String
  nk           : String
  rivk         : String
  ivk          : String
  pkd          : String
  internalRivk : String
  internalIvk  : String
  value        : Nat
  rho          : String
  seed         : String
  cmx          : String
  nf           : String
  gd           : Nat × Nat
  deriving Inhabited

/-- The number with little-endian bytes the hex string `s`. -/
def number (s : String) : Nat := ofLittleEndian (hex s)

/-- The statement's formulas give the vector's values. -/
def KeyVector.agrees (v : KeyVector) : Bool :=
  let sk := littleEndian 32 (number v.sk)
  let k := fastKeys parameters sk
  let ask := scalar (expandSeed sk 0x06)
  let akOdd := (encode k.authorizationPoint)[31].getLsbD 7
  let rivk := scalar (expandSeed sk 0x08)
  let internalRivk := scalar (expandSeed (littleEndian 32 rivk) 0x83
    (hex v.ak ++ (littleEndian 32 k.nk.val).toList))
  let gd := affine v.gd
  let pk := fastMultiple gd (scalar k.externalIvk.val)
  let note : Opening := ⟨gd, littleEndian 32 (number v.seed), BitVec.ofNat 64 v.value⟩
  let rho := field (number v.rho)
  let orchardRandomness := scalar (expandSeed note.seed 0x05 (hex v.rho))
  let commitment := commitmentWith parameters note pk rho orchardRandomness
  let ivkMessage := bits (extract k.authorizationPoint).val 255 ++ bits k.nk.val 255
  number v.ask == (if akOdd then scalarModulus - ask else ask) &&
    (extract k.authorizationPoint).val == number v.ak &&
    k.nk.val == number v.nk &&
    rivk == number v.rivk &&
    k.externalIvk.val == number v.ivk &&
    internalRivk == number v.internalRivk &&
    k.internalIvk.val == number v.internalIvk &&
    (encode pk).toList == hex v.pkd &&
    rho.val == number v.rho &&
    (extract commitment).val == number v.cmx &&
    (nullifierWith parameters k.nk rho (notePsi note rho) commitment).val == number v.nf &&
    Sequential.hash parameters parameters.qIvk ivkMessage ==
      some (sinsemillaHash parameters parameters.qIvk ivkMessage) &&
    Sequential.hash parameters parameters.qNote (noteBits note pk rho) ==
      some (sinsemillaHash parameters parameters.qNote (noteBits note pk rho))

/-- The vectors. -/
def keyVectors : List KeyVector := [''']
    entries = []
    for row in rows(directory, "orchard_key_components.json"):
        (sk, ask, ak, nk, rivk, ivk, _ovk, _dk, _d, pkd, internal_rivk, internal_ivk, _, _,
         value, rho, seed, cmx, nf) = row
        gd = multiple(decompress(pkd), pow(number(ivk), -1, R))
        entries.append(f'''
  {{ sk := "{sk}",
    ask := "{ask}",
    ak := "{ak}",
    nk := "{nk}",
    rivk := "{rivk}",
    ivk := "{ivk}",
    pkd := "{pkd}",
    internalRivk := "{internal_rivk}",
    internalIvk := "{internal_ivk}",
    value := {value},
    rho := "{rho}",
    seed := "{seed}",
    cmx := "{cmx}",
    nf := "{nf}",
    gd := {pair_literal(gd, 6)} }}''')
    out.append(",".join(entries) + "]\n")
    out.append('''
/-- Whether a point is on the curve can be computed. -/
local instance : (P : Point) → Decidable P.onCurve
  | .identity => isTrue trivial
  | .affine x y => inferInstanceAs (Decidable (y * y = x * x * x + field 5))

/-- Each vector's `gd` is a point of the curve; Lean's kernel checks it. -/
theorem gd_onCurve : ∀ v ∈ keyVectors, (affine v.gd).onCurve := by
  decide +kernel
''')
    for i in range(len(entries)):
        out.append(f"\n#guard keyVectors[{i}]!.agrees\n")
    out.append("\nend RecoveryJoinSplit.Orchard.Vectors\n")
    return "".join(out)


def generate(directory, root):
    files = {
        "Blake2bVectors.lean": blake2b_file,
        "Blake3DeriveKeyVectors.lean": blake3_file,
        "PoseidonVectors.lean": poseidon_file,
        "SinsemillaVectors.lean": sinsemilla_file,
        "OrchardKeyVectors.lean": keys_file,
    }
    for name, make in files.items():
        (root / "Epoch/Tests" / name).write_text(make(directory))
        print(f"Epoch/Tests/{name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("command", choices=["fetch", "constants", "generate"])
    parser.add_argument("directory", type=Path, help="where the sources are kept")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent,
                        help="the repository's root")
    arguments = parser.parse_args()
    if arguments.command == "fetch":
        fetch(arguments.directory)
    elif arguments.command == "constants":
        sys.exit(1 if constants(arguments.directory, arguments.root) else 0)
    else:
        generate(arguments.directory, arguments.root)


if __name__ == "__main__":
    main()
