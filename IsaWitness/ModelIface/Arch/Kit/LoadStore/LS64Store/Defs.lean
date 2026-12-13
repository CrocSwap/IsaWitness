/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: the FEAT_LS64 stores

* `st64_run`: ST64B's execute as `st64Prog`: the enable check, the data draw (4985), the address and
value draws,
  the LS64 descriptor, the eight reads of `X[t+i]` assembled into the 512-bit datum, the base, the
  store. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.LdstKit.BigEnd (bigEndProg bigEndProg_run bigEndState_regs bigEndState bigEnd0)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

omit hMF in
/-- Lane `i` of the stored datum. -/
def st64Upd (data : BitVec 512) (i : Nat) (v : BitVec 64) : BitVec 512 :=
  Sail.BitVec.updateSubrange data (Sail.Int.toNatChecked ((63 +i (64 *i (i : Int)))))
    (Sail.Int.toNatChecked ((64 *i (i : Int)))) (Sail.BitVec.castWidth v)

omit hMF in
def st64Val (v : BitVec 64) (be : Bool) : BitVec 64 := if be then reverse_endianness v else v

omit hMF in
/-- The Sail loop body of the stores. -/
noncomputable def st64Step (acctype : AccessType) (t : Nat) (i : Int) (a : BitVec 512 × BitVec 64) :
    SailM (BitVec 512 × BitVec 64) := do
  let (data, _) := a
  let w ← X_read (t +i i) 64
  let be ← BigEndian acctype
  let v : BitVec 64 := if be then reverse_endianness w else w
  pure (Sail.BitVec.updateSubrange data (Sail.Int.toNatChecked ((63 +i (64 *i i))))
    (Sail.Int.toNatChecked ((64 *i i))) (Sail.BitVec.castWidth v), v)

omit hMF in
def st64Lower (Rt : BitVec 5) (i : Nat) (data : BitVec 512) (k : BitVec 512 → Prog) : Prog :=
  .peek (rd64 (Rt + BitVec.ofNat 5 i)) fun w =>
      bigEndProg fun be => k (st64Upd data i (st64Val w be))

omit hMF in
/-- The three stores share everything before the store call. -/
def st64Prog (Rn Rt : BitVec 5) (tc : Bool) (store : BitVec 64 → BitVec 512 → AccessDescriptor →
    Prog) : Prog :=
  .choose 4985 (.bits 512) fun d0 =>
      .bump 4986 <| .bump 4987 <| accLS64Prog .MemOp_STORE tc fun acc =>
    RangeTransfer.program 8 (st64Lower Rt) d0 fun data =>
        baseProg Rn fun addr => store addr data acc

omit hMF in
/-- ST64B: `ls64Check`, then `st64Prog` with the plain 64-byte store. -/
def st64bProg (Rn Rt : BitVec 5) (tc : Bool) : Prog :=
  ls64Check <| st64Prog Rn Rt tc fun addr data acc =>
      .call (fun _ => .mem (.store64B addr data acc)) fun _ => speTail

end IsaWitness.Std.LdstKit
