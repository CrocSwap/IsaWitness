/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bBiStageOneFinal
public import IsaWitness.Chip.GB10.SveRetiredMemory
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Chip.GB10.SveStageOneFinish
public import IsaWitness.Chip.GB10.SveStageOneByte
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveCrossFaultSat
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
public import IsaWitness.Chip.GB10.St1bBiTransferCut
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import all IsaWitness.Std.Forms.Sve.St1bBi.Binding
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.St1bBi.Decode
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
public import IsaWitness.Chip.GB10.SveDecodeOk
public import IsaWitness.Chip.GB10.SveTopOutcome
public import IsaWitness.Chip.GB10.SveWordWitness
public import IsaWitness.Chip.GB10.SveLibcSelect

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.Forms.Sve.Bytes
set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

public theorem st1bBi_sat_prepare (s sX u : State)
    (init : s.regs = Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs)
    (hg : sX.regs.gpr = s.regs.gpr) (hp : sX.regs._P = s.regs._P)
    (hz : sX.regs._Z = s.regs._Z) (ur : u.regs = Register.SEE.set st1bBi.seeIndex sX.regs) :
    ∃ (v : State) (a : AccessDescriptor), v.regs = u.regs ∧ v.mem = u.mem ∧
      SveByteWriteQ v 1 a ∧ ∀ t, Mem_set 0#64 1 a 123#8 v = .ok () t →
        (finish ⟨0,0,0,0,0⟩ 128).run u = .ok () t := by
  let x : Fields := ⟨0,0,0,0,0⟩
  have mask : pValue (pg x) 16 u.regs = 1#16 := by
    unfold pValue
    rw [ur]
    change Sail.BitVec.castWidth (Sail.BitVec.extractLsb sX.regs._P[pg x] (Sail.Int.toNatChecked (16 -i 1)) 0) = 1#16
    rw [hp,init]
    rfl
  have base0 : Bytes.base x.rn u.regs = 0#64 := by
    rw [ur]
    change (sX.regs.gpr[x.rn.toNat]?).getD 0 = 0#64
    rw [hg,init]
    rfl
  obtain ⟨v,seed,vr,vm,_,go⟩ :=
    St1bBiRegistry.active_transfer_cut x 128 u 1#16 mask (by decide +kernel) (.inl (by decide +kernel))
  refine ⟨v,_,vr,vm,sveByteWriteQ_accSVEV2 v false true true seed,?_⟩
  intro t ok
  have source : zValue (zt x) 128 u.regs = 123#128 := by
    unfold zValue
    rw [ur]
    change Sail.BitVec.castWidth (Sail.BitVec.extractLsb sX.regs._Z[zt x] (Sail.Int.toNatChecked (128 -i 1)) 0) = 123#128
    rw [hz,init]
    exact source_zero
  refine go.trans ?_
  rw [base0,source,← vr]
  exact store_bridge (v := v) (t := t) (seed := seed) ok
end IsaWitness.Chip.GB10
