/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveIdleTerminal
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Chip.GB10.Ld1bBiFinishBase
public import IsaWitness.Chip.GB10.SveBaseOutcome
public import IsaWitness.Chip.GB10.Ld1bBiEmptyWalk
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
public import IsaWitness.Chip.GB10.Ld1bEmptyWalk
public import IsaWitness.Chip.GB10.SveEmptyMask
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Chip.GB10.Ld1bRegistryLoad
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveTracePrefix
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip

/-- The model may check SP even without active lanes. Both choices have an outcome. -/
public theorem idle_finish_terminal (x : Fields) (vl : Nat) (s : State) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs) (mask : pValue (pg x) (predicateSize vl) s.regs = 0) :
    CntdTerminal (finish x vl).run s := by
  let m := (0 : BitVec (predicateSize vl))
  obtain ⟨u,orig,init,data,acc,ur,_,_,eq⟩ := finish_base x vl s m mask
  let k := transfer x m init data acc
  have up := Decode.cycleExecReady_sameRegs (t := u) ur phase
  have mt : MatchesChipFull gb10 u.regs := by rw [ur]; exact matched
  have out := sve_idle_terminal x.rn (k orig) (.peek (Bytes.base x.rn) k) u up mt (by
    intro v _ vp
    obtain ⟨z,ok,_,_,hp⟩ := empty_phase_vl v vp (zt x) (address x.imm4.toInt (predicateSize vl) orig)
      acc data init m (fun j => sve_active_zero _ 8 j)
    change (k orig).run v = .ok () z at ok
    refine ⟨⟨noME_of_ok ok, ?_⟩, ?_⟩
    · rw [ok]
      trivial
    · intro _
      rw [ok]
      exact ((cycleExecReady_iff z).1 hp).1.btt)
  have off : Mask.anyActive m 8 = false := sve_anyActive_zero _ 8
  rw [off] at eq
  exact CntdTerminal.transfer ur eq out

end IsaWitness.Chip.GB10.Ld1bRegistry
