/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLateFinish
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Body
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Fields
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveTopOutcome

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.Forms.Sve.Bytes
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

public theorem ld1b_late_decode {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn 0xa400a000#32)
    (init : s.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs) :
    ∃ u : State, u.regs = Register.SEE.set ld1bBi.seeIndex sX.regs ∧ u.mem = sX.mem ∧
      ∀ (real : Type) [SailReal real],
        (__DecodeA64 (real := real) sX.regs._PC.toNat 0xa400a000#32 : SailM Unit) sX =
          (finish ⟨0,0,0,0⟩ 128).run u := by
  let x : Fields := ⟨0,0,0,0⟩
  have enc : encode x = 0xa400a000#32 := by change encode ⟨0,0,0,0⟩ = _; decide +kernel
  obtain ⟨u,ur,um,route⟩ := sve_late_finish H reach init ld1bBi.seeIndex (finish x)
  refine ⟨u,ur,um,?_⟩
  intro real _
  have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
  let entry : State := {sX with regs := Register.SEE.set ld1bBi.seeIndex sX.regs}
  have on := (sve_late_gates H reach init).2.2.2.2.2.2.2.2.2.2.1
  rw [← enc,(binding x).dispatch real _ sX (decide_eq_true ready.seeLt)]
  exact (decode_eq x entry true ⟨ready.el0,ready.aarch64,ready.noAArch32Above,ready.aa64el0,
    ready.securityEncoding,ready.implementationParameters⟩ on).trans route

end IsaWitness.Chip.GB10
