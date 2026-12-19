import Epoch.Gadgets.MembershipKeys
import Epoch.Spec.RecoveryJoinSplit

/-!
# The context keys of the recovery tree, proved

Each key of `Epoch/Gadgets/MembershipKeys.lean` is BLAKE3's key of its context string
(`Blake3.contextKey`), as the specification hashes it. The kernel evaluates the specification on
each string: one compression of the string's block, in a theorem of its own.
-/

namespace Gadgets.Membership

open RecoveryJoinSplit

/-- **The leaf key.** Its words are the key of the leaf's context. -/
theorem leafKey_eq : Blake3.keyWords (Blake3.contextKey (utf8 leafContext)) = leafKey := by
  decide +kernel

/-- The words of `level`'s key are the key of the level's context. -/
private abbrev ParentKey (level : Fin 32) : Prop :=
  Blake3.keyWords (Blake3.contextKey (utf8 (parentContext level.val))) = parentKeys[level]

/-! One theorem a level: the kernel decides each separately, where deciding all 32 together
takes it over 4 GB. -/

private theorem parentKey_0 : ParentKey ⟨0, by decide⟩ := by decide +kernel
private theorem parentKey_1 : ParentKey ⟨1, by decide⟩ := by decide +kernel
private theorem parentKey_2 : ParentKey ⟨2, by decide⟩ := by decide +kernel
private theorem parentKey_3 : ParentKey ⟨3, by decide⟩ := by decide +kernel
private theorem parentKey_4 : ParentKey ⟨4, by decide⟩ := by decide +kernel
private theorem parentKey_5 : ParentKey ⟨5, by decide⟩ := by decide +kernel
private theorem parentKey_6 : ParentKey ⟨6, by decide⟩ := by decide +kernel
private theorem parentKey_7 : ParentKey ⟨7, by decide⟩ := by decide +kernel
private theorem parentKey_8 : ParentKey ⟨8, by decide⟩ := by decide +kernel
private theorem parentKey_9 : ParentKey ⟨9, by decide⟩ := by decide +kernel
private theorem parentKey_10 : ParentKey ⟨10, by decide⟩ := by decide +kernel
private theorem parentKey_11 : ParentKey ⟨11, by decide⟩ := by decide +kernel
private theorem parentKey_12 : ParentKey ⟨12, by decide⟩ := by decide +kernel
private theorem parentKey_13 : ParentKey ⟨13, by decide⟩ := by decide +kernel
private theorem parentKey_14 : ParentKey ⟨14, by decide⟩ := by decide +kernel
private theorem parentKey_15 : ParentKey ⟨15, by decide⟩ := by decide +kernel
private theorem parentKey_16 : ParentKey ⟨16, by decide⟩ := by decide +kernel
private theorem parentKey_17 : ParentKey ⟨17, by decide⟩ := by decide +kernel
private theorem parentKey_18 : ParentKey ⟨18, by decide⟩ := by decide +kernel
private theorem parentKey_19 : ParentKey ⟨19, by decide⟩ := by decide +kernel
private theorem parentKey_20 : ParentKey ⟨20, by decide⟩ := by decide +kernel
private theorem parentKey_21 : ParentKey ⟨21, by decide⟩ := by decide +kernel
private theorem parentKey_22 : ParentKey ⟨22, by decide⟩ := by decide +kernel
private theorem parentKey_23 : ParentKey ⟨23, by decide⟩ := by decide +kernel
private theorem parentKey_24 : ParentKey ⟨24, by decide⟩ := by decide +kernel
private theorem parentKey_25 : ParentKey ⟨25, by decide⟩ := by decide +kernel
private theorem parentKey_26 : ParentKey ⟨26, by decide⟩ := by decide +kernel
private theorem parentKey_27 : ParentKey ⟨27, by decide⟩ := by decide +kernel
private theorem parentKey_28 : ParentKey ⟨28, by decide⟩ := by decide +kernel
private theorem parentKey_29 : ParentKey ⟨29, by decide⟩ := by decide +kernel
private theorem parentKey_30 : ParentKey ⟨30, by decide⟩ := by decide +kernel
private theorem parentKey_31 : ParentKey ⟨31, by decide⟩ := by decide +kernel

/-- **The node keys.** The words of each level's key are the key of the level's context. -/
theorem parentKeys_eq : ∀ level : Fin 32,
    Blake3.keyWords (Blake3.contextKey (utf8 (parentContext level.val))) = parentKeys[level]
  | ⟨0, _⟩ => parentKey_0
  | ⟨1, _⟩ => parentKey_1
  | ⟨2, _⟩ => parentKey_2
  | ⟨3, _⟩ => parentKey_3
  | ⟨4, _⟩ => parentKey_4
  | ⟨5, _⟩ => parentKey_5
  | ⟨6, _⟩ => parentKey_6
  | ⟨7, _⟩ => parentKey_7
  | ⟨8, _⟩ => parentKey_8
  | ⟨9, _⟩ => parentKey_9
  | ⟨10, _⟩ => parentKey_10
  | ⟨11, _⟩ => parentKey_11
  | ⟨12, _⟩ => parentKey_12
  | ⟨13, _⟩ => parentKey_13
  | ⟨14, _⟩ => parentKey_14
  | ⟨15, _⟩ => parentKey_15
  | ⟨16, _⟩ => parentKey_16
  | ⟨17, _⟩ => parentKey_17
  | ⟨18, _⟩ => parentKey_18
  | ⟨19, _⟩ => parentKey_19
  | ⟨20, _⟩ => parentKey_20
  | ⟨21, _⟩ => parentKey_21
  | ⟨22, _⟩ => parentKey_22
  | ⟨23, _⟩ => parentKey_23
  | ⟨24, _⟩ => parentKey_24
  | ⟨25, _⟩ => parentKey_25
  | ⟨26, _⟩ => parentKey_26
  | ⟨27, _⟩ => parentKey_27
  | ⟨28, _⟩ => parentKey_28
  | ⟨29, _⟩ => parentKey_29
  | ⟨30, _⟩ => parentKey_30
  | ⟨31, _⟩ => parentKey_31
  | ⟨n + 32, h⟩ => absurd h (by omega)

end Gadgets.Membership
