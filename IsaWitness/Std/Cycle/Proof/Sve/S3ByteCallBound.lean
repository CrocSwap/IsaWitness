/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteLandQ
public import IsaWitness.Std.Cycle.Proof.S3GapWriteV2
public import IsaWitness.Std.Cycle.Proof.S3GapOpenKinds
public import IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3CensusDefectScope

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- The six call kinds in stage one. The call census supplies either an ordinary
data access or a one-byte SVE access, at the actual call state. -/
theorem sveCall_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : IsaWitness.Std.State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (hM : Mem.Store.MemPremises sX)
    (hI : ExecInvW W sX u) {α : Type} (c : Call α)
    (hk : c.kind ∈ [.branchTargetException,.fpAccessTrap,.takeException,.spAlignmentFault,.read,.write])
    (hQ : CensusEncQSve u c)
    (hEL3 : ∀ e, EL3TrapCallR u e →
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run u)) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((c.run : SailM α) u) := by
  cases c with
  | exc e =>
    exact (excArgs_gap e hI (hQ.1 trivial)).elim (exc_runOK2_of_premise hW ha64 hI e) (hEL3 e)
  | mem mc =>
    cases mc with
    | read va n acc =>
      have h := hQ.1 trivial
      simp only [LandByteQ] at h
      rcases h with old | byte
      · exact memRead_runOK2_of_premise hW ha64 hI (memReadPremise_of_readQ_any hB hM hI
          (readQ_of (va := va) (n := n) (acc := acc) old))
      · exact memRead_runOK2_of_premiseV2 hW ha64 hI (memReadPremiseV2_of_sveByteReadQ hB hM hI byte)
    | write va n acc v =>
      have h := hQ.1 trivial
      simp only [LandByteQ] at h
      rcases h with old | byte
      · exact memWrite_runOK2_of_writeV2 (va := va) (n := n) (acc := acc) (v := v) hW ha64 hB hM hI old
      · exact memWrite_runOK2_of_premiseV2 hW ha64 hB hI
          (memWritePremiseV2_of_sveByteWriteQ hW ha64 hB hM hI v byte)
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | _ => simp [Call.kind] at hk

end
end IsaWitness.Std.Cycle.Proof
