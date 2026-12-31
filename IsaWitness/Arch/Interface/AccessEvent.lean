/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Std.AccessEvent
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate
open IsaWitness.Std (State)

/-- A data access (burn-3 V1): explicit GPR accesses and the vector/zeroing data accesses (ASIMD,
SVE, SME, `DC ZVA`, GCS). Translation-table walks and their AF/DBM descriptor updates (`AK_ttw`),
instruction fetches (`AK_ifetch`) and cache/AT/SPE operations are not data accesses: they fall
under the C0 translation/TLB discipline. -/
def DataKind (kind : Sail.ConcurrencyInterfaceV1.Access_kind arm_acc_type) : Prop :=
  match kind with
  | .AK_explicit _ => True
  | .AK_arch (.SAcc_NT_GPR _) | .AK_arch (.SAcc_NT_ASIMD _) => True
  | .AK_arch (.SAcc_NT_SVE _) | .AK_arch (.SAcc_NT_SME _) => True
  | .AK_arch (.SAcc_ASIMD _) => True
  | .AK_arch (.SAcc_SVE _) => True
  | .AK_arch (.SAcc_SME _) => True
  | .AK_arch (.SAcc_DCZero _) => True
  | .AK_arch (.SAcc_GCS _) => True
  | _ => False

def readsPA (e : Event) (p : Nat) : Prop :=
  match e with
  | .memRead pa size _ kind _ => DataKind kind ∧ pa ≤ p ∧ p < pa + size
  | _ => False

def writesPA (e : Event) (p : Nat) : Prop :=
  match e with
  | .memWrite pa size _ kind _ _ => DataKind kind ∧ pa ≤ p ∧ p < pa + size
  | _ => False

/-- A synchronizing access (A-F7e, D1573): an LDAR/STLR-family access, i.e. explicit, plain
(non-exclusive, non-RMW) and release/acquire (not RCpc). -/
def isSyncAccess (e : Event) : Prop :=
  match e with
  | .memRead _ _ _ (.AK_explicit k) _ => k.variety = .AV_plain ∧ k.strength = .AS_rel_or_acq
  | .memWrite _ _ _ (.AK_explicit k) _ _ => k.variety = .AV_plain ∧ k.strength = .AS_rel_or_acq
  | _ => False

/-- The 32-bit instruction word at the PC of `s`, read through the EL0 view (little-endian). -/
def instrWord (s : State) : Option (BitVec 32) := do
  let pc := s.regs._PC
  let b0 ← el0ReadByte? s pc
  let b1 ← el0ReadByte? s (pc + 1)
  let b2 ← el0ReadByte? s (pc + 2)
  let b3 ← el0ReadByte? s (pc + 3)
  pure (BitVec.ofNat 32 (b0.toNat + 0x100 * b1.toNat + 0x10000 * b2.toNat + 0x1000000 * b3.toNat))

/-- The LDAR/STLR instruction class (LDAR/LDARB/LDARH and
STLR/STLRB/STLRH; `o0 = 1`). LDLAR/STLLR (FEAT_LOR, `o0 = 0`) log the same access kind (`AV_plain`,
`AS_rel_or_acq`: the Sail `AccessDescriptor_to_Access_kind` drops `limitedordered`) but are ordered
only within a LORegion, so they are excluded by instruction class. Fixed bits: size:001000:1:L:0:
11111:o0=1:11111. -/
def ldarStlrClass (w : BitVec 32) : Prop := w &&& 0x3FBFFC00#32 = 0x089FFC00#32

/-- A synchronizing access of a cycle from state `s`: an LDAR/STLR-family access (`isSyncAccess`)
made by an instruction of the LDAR/STLR class. -/
def SyncAccessAt (s : State) (e : Event) : Prop :=
  isSyncAccess e ∧ ∃ w, instrWord s = some w ∧ ldarStlrClass w

end IsaWitness.Std.AccessEvent
end
