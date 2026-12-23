#!/usr/bin/env bash
# Checks that `Surface.lean` refuses what it should refuse: each case below changes the
# statements, or a file they are stated with, and the check must fail with the message expected.
# A check that has never been seen to fail is not known to check anything. Run from the
# repository's root, with the files it edits unchanged; each is restored after its case.
set -u

fail=0
edited=()

# append FILE TEXT, prepend FILE TEXT: change a file, keeping the original to restore.
keep() { [ -e "$1.orig" ] || { cp "$1" "$1.orig"; edited+=("$1"); }; }
append() { keep "$1"; printf '\n%s\n' "$2" >> "$1"; }
prepend() { keep "$1"; printf '%s\n' "$2" | cat - "$1.orig" > "$1"; }
restore() { for f in ${edited[@]+"${edited[@]}"}; do mv "$f.orig" "$f"; done; edited=(); }

# refused NAME MESSAGE: after the edits of a case, the check must fail with MESSAGE.
refused() {
  local out
  if out=$(lake build Statements 2>&1 >/dev/null && lake env lean Surface.lean 2>&1); then
    echo "NOT REFUSED: $1"; fail=1
  elif ! grep -qF "$2" <<<"$out"; then
    echo "REFUSED FOR ANOTHER REASON: $1"; echo "$out" | tail -5; fail=1
  else
    echo "refused: $1"
  fi
  restore
}

unread="which is neither audited nor named"
check="a statement reads VK.check, in Epoch.Check.VK, $unread"
args="(c : Arithmetization.Circuit) (b : ByteArray)"

append Statements.lean "theorem unlisted : True := sorry"
refused "a statement that is not listed for the comparator" \
  "stated in Statements.lean but not listed in comparator.json: unlisted"

append Statements.pinned "unlisted : True"
refused "a record of the statements that is not what they are" \
  "the statements, as elaborated, are not those Statements.pinned records"

append Statements.lean "theorem readsCompiler : Arithmetization.ceilLog2 1 = 0 := sorry"
refused "a statement that reads a definition outside the audited files" \
  "a statement reads Arithmetization.ceilLog2, in Epoch.Arithmetization.Compile, $unread"

prepend Statements.lean "import Main.Pack"
append Statements.lean "theorem readsMain : main [] = main [] := sorry"
refused "a statement that reads a definition outside this repository's library" \
  "a statement reads main, in Main.Pack, $unread"

prepend Epoch/Spec/TransactionWithoutSpendAuthority.lean "import Main.Pack"
refused "an audited file that imports a file of another library of this repository" \
  "the audited module Epoch.Spec.TransactionWithoutSpendAuthority imports Main.Pack, which is not audited"

append Statements.lean "theorem hypothesis (n : Nat)
    (h : TransactionWithoutSpendAuthority.circuit n = TransactionWithoutSpendAuthority.circuit 0) : True := sorry"
refused "a named circuit in a hypothesis" \
  "a statement reads TransactionWithoutSpendAuthority.circuit outside a system it says something of"

append Statements.lean \
  "theorem besideSystem : ((TransactionWithoutSpendAuthority.circuit 1).exported false).gateLog = 0 := sorry"
refused "a named system that the statement reads, and does not say what it accepts" \
  "a statement reads Arithmetization.Circuit.exported outside a system it says something of"

append Statements.lean "theorem concludes $args : VK.check c true b = true := sorry"
refused "the program assumed to accept, in a conclusion" "$check"

append Statements.lean \
  "theorem refuses $args (h : VK.check c true b = false) : VK.readSystem b = none := sorry"
refused "the program assumed to accept, assumed to refuse" "$check"

append Statements.lean \
  "theorem negated $args (h : ¬ VK.check c true b = true) : VK.readSystem b = none := sorry"
refused "the program assumed to accept, under a negation" "$check"

append Statements.lean \
  "theorem nested $args (h : VK.check c true b = true → False) : VK.readSystem b = none := sorry"
refused "the program assumed to accept, on the left of a hypothesis" "$check"

append Statements.lean \
  "theorem another (n : Nat) (h : VK.sameForm [n] [] = true) : VK.readSystem .empty = none := sorry"
refused "another program assumed to accept" \
  "a statement reads VK.sameForm, in Epoch.Check.VK, $unread"

append Epoch/Circuits/TransactionWithoutSpendAuthority.lean \
  "namespace TransactionWithoutSpendAuthority
scoped macro_rules | \`(Relation \$n) => \`(fun (_ : Statement \$n) (_ : Witness \$n) => True)
end TransactionWithoutSpendAuthority"
refused "a macro, outside the audited files, that changes how a statement is read" \
  "Circuits.TransactionWithoutSpendAuthority defines syntax, a macro or an elaborator"

append Statements.lean "/-- A relation that reads a circuit. -/
def reads (n : Nat) : Prop := ((TransactionWithoutSpendAuthority.circuit n).exported false).gateLog = 0
theorem readsCircuit : reads 0 := sorry"
refused "a definition beside the statements that reads a named circuit" \
  "the audited definition reads reads Arithmetization.Circuit.exported, which is named"

keep comparator.json
sed -i.bak 's/"propext",/"propext", "sorryAx",/' comparator.json && rm comparator.json.bak
refused "a comparator that is asked to allow another axiom" \
  "comparator.json does not check Epoch.Theorems against Statements"

lake build Statements >/dev/null 2>&1
exit $fail
