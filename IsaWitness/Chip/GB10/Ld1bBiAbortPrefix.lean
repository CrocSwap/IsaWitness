/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bPrefixFault
public import IsaWitness.Chip.GB10.Ld1bBiFinishAbortTrace
public import IsaWitness.Chip.GB10.Ld1bWalkTrace
import all IsaWitness.Chip.GB10.Ld1bBiFinishLevel
public import IsaWitness.Chip.GB10.Ld1bWalkLevel
import IsaWitness.Chip.GB10.SveActiveBase
import IsaWitness.Chip.GB10.SveEmptyBase
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveBaseProfile
public import IsaWitness.Chip.GB10.Ld1bWalkProfile
import all IsaWitness.Chip.GB10.Ld1bBiSeedCut
import all IsaWitness.Std.Base.Run.Defs
public import IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
public import IsaWitness.Chip.GB10.Ld1bAbortPost
import all IsaWitness.Chip.GB10.Ld1bBiCompletedRelease
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Chip.GB10.Ld1bBiExactQuery
public import IsaWitness.Chip.GB10.Ld1bBiSeedCut
public import IsaWitness.Chip.GB10.Ld1bCompletedPost
import all IsaWitness.Chip.GB10.Ld1bBiExactTransfer
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
public import IsaWitness.Chip.GB10.Ld1bBiInactiveRelease
public import IsaWitness.Chip.GB10.Ld1bBiExactTransfer
public import IsaWitness.Chip.GB10.Ld1bBiGuardRelease
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Chip.GB10.Ld1bBiIdleRelease
public import IsaWitness.Chip.GB10.SveSelectedWord
import IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.SimdLength IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve

namespace Ld1bRegistry

@[expose] def PrefixTrace (x : Fields) (vl : Nat) (t z : State) : Prop :=
  let n := predicateSize vl
  let m := pValue (pg x) n t.regs
  let addr := address x.imm4.toInt n (Bytes.base x.rn t.regs)
  ∃ (v : State) (seed : AccessDescriptor) (d : BitVec 8) (i : BitVec vl),
    let acc := Mem.accSVEV2 .MemOp_LOAD false true (x.rn.toNat != 31) seed t.regs
    v.regs = t.regs ∧ v.mem = t.mem ∧
    (load m (zt x) n addr acc d i).run v = .error (.User (.Error_ExceptionTaken ())) z ∧
    Ld1bPrefixFault m n addr acc v z

/-- Strengthen a decoder fault trace to the exact active read prefix. -/
theorem abort_prefix {x : Fields} {s t z : State} {vl : Nat}
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (tr : t.regs = Register.SEE.set ld1bBi.seeIndex s.regs) (tm : t.mem = s.mem)
    (phase : CycleExecReady t) (trace : AbortTrace x vl t z) : PrefixTrace x vl t z := by
  obtain ⟨v,seed,d,i,vr,vm,ran,_⟩ := trace
  have pv := Decode.cycleExecReady_sameRegs (t := v) vr phase
  obtain ⟨back,prem,hI⟩ := sve_walk_frame ram mem inv (vr.trans tr) (vm.trans tm) pv
  have enc : ThisInstrA64 v.regs := by
    rw [vr,tr]
    exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  have mt : MatchesChipFull gb10 v.regs := by rw [vr,tr]; exact matched
  have hq := sveByteReadQ_accSVEV2 v false true (x.rn.toNat != 31) seed
  rw [vr] at hq
  exact ⟨v,seed,d,i,vr,vm,ran,ld1b_prefix_fault _ _ _ _ _ _ hI.1.1.1.1.user.aarch64
    back prem hI hq enc mt ran⟩

end Ld1bRegistry
end IsaWitness.Chip.GB10
end
