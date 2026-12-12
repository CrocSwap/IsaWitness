/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLateFinish
public import IsaWitness.Chip.GB10.SveStageOneFrame
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Forms.Sve.St1bBi.Binding
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveDecodeOk

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.Forms.Sve.Bytes
set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

/-- The sparse store reaches its actual continuation. A taken exception
from that continuation propagates through DecodeExecute unchanged. -/
public theorem st1b_late_decode {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn 0xe400e000#32)
    (init : s.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs) :
    ∃ u : State, u.regs = Register.SEE.set st1bBi.seeIndex sX.regs ∧ u.mem = sX.mem ∧
      (__DecodeA64 (real := real) sX.regs._PC.toNat 0xe400e000#32 : SailM Unit) sX =
        (finish ⟨0,0,0,0,0⟩ 128).run u ∧
      ∀ z, (finish ⟨0,0,0,0,0⟩ 128).run u = .error (.User (.Error_ExceptionTaken ())) z →
        (__DecodeExecute (real := real) .__A64 0xe400e000#32 : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z := by
  let x : Fields := ⟨0,0,0,0,0⟩
  have enc : encode x = 0xe400e000#32 := by change encode ⟨0,0,0,0,0⟩ = _; decide +kernel
  obtain ⟨u,ur,um,route⟩ := sve_late_finish H reach init st1bBi.seeIndex (finish x)
  have dec : (__DecodeA64 (real := real) sX.regs._PC.toNat 0xe400e000#32 : SailM Unit) sX =
      (finish x 128).run u := by
    have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    let entry : State := {sX with regs := Register.SEE.set st1bBi.seeIndex sX.regs}
    have on := (sve_late_gates H reach init).2.2.2.2.2.2.2.2.2.2.1
    rw [← enc,(binding x).dispatch real _ sX (decide_eq_true ready.seeLt)]
    exact (decode_eq x entry true ⟨ready.el0,ready.aarch64,ready.noAArch32Above,ready.aa64el0,
      ready.securityEncoding,ready.implementationParameters⟩ on).trans route
  refine ⟨u,ur,um,dec,?_⟩
  intro z bad
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  have phase := (sve_fetch_frame H reach mem).1
  have clean : NoSee ((__DecodeA64 (real := real) sX.regs._PC.toNat 0xe400e000#32 : SailM Unit) sX) := by
    rw [dec.trans bad]
    trivial
  exact (decodeExecute_eq_of_noSee _ _ ((cycleExecReady_iff sX).1 phase).1.off clean).trans (dec.trans bad)

end IsaWitness.Chip.GB10
