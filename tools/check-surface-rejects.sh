#!/usr/bin/env bash
# Checks that `Surface.lean` refuses statements it should refuse: each case below adds one bad
# statement to `Statements.lean`, and the check must fail with the message expected. A check
# that has never been seen to fail is not known to check anything. Run from the repository's
# root, with `Statements.lean` unchanged; it is restored after each case.
set -u

fail=0
try() {
  local name="$1" expected="$2" statement="$3"
  cp Statements.lean Statements.lean.orig
  printf '\n%s\n' "$statement" >> Statements.lean
  local out
  if out=$(lake build Statements 2>&1 >/dev/null && lake env lean Surface.lean 2>&1); then
    echo "NOT REFUSED: $name"; fail=1
  elif ! grep -qF "$expected" <<<"$out"; then
    echo "REFUSED FOR ANOTHER REASON: $name"; echo "$out" | tail -5; fail=1
  else
    echo "refused: $name"
  fi
  mv Statements.lean.orig Statements.lean
}

unread="which is neither audited nor named"

try "a statement that is not listed for the comparator" \
  "stated in Statements.lean but not listed in comparator.json: unlisted" \
  "theorem unlisted : True := sorry"

try "a statement that reads a definition outside the audited files" \
  "a statement reads Arithmetization.ceilLog2, in Epoch.Arithmetization.Compile, $unread" \
  "theorem readsCompiler : Arithmetization.ceilLog2 1 = 0 := sorry"

try "a program assumed to accept, in a conclusion" \
  "a statement reads VK.check, in Epoch.Check.VK, $unread" \
  "theorem concludes (c : Arithmetization.Circuit) (b : ByteArray) : VK.check c true b = true := sorry"

try "a program assumed to refuse" \
  "a statement reads VK.check, in Epoch.Check.VK, $unread" \
  "theorem refuses (c : Arithmetization.Circuit) (b : ByteArray) (h : VK.check c true b = false) : VK.readSystem b = none := sorry"

try "a program assumed to accept, under a negation" \
  "a statement reads VK.check, in Epoch.Check.VK, $unread" \
  "theorem negated (c : Arithmetization.Circuit) (b : ByteArray) (h : ¬ VK.check c true b = true) : VK.readSystem b = none := sorry"

try "a program assumed to accept, on the left of a hypothesis" \
  "a statement reads VK.check, in Epoch.Check.VK, $unread" \
  "theorem nested (c : Arithmetization.Circuit) (b : ByteArray) (h : VK.check c true b = true → False) : VK.readSystem b = none := sorry"

lake build Statements >/dev/null 2>&1
exit $fail
