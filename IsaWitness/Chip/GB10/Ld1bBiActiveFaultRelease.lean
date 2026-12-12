/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiActiveFaultOutcome
public import IsaWitness.Chip.GB10.SveFaultRelease
import IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
public import IsaWitness.Chip.GB10.Ld1bBiAlignedSat
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
public import IsaWitness.Chip.GB10.Ld1bBiDecodeOutcome
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.SimdLength
open IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

theorem gb10_ld1bBi_active_fault_release {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : RegistryV2.Ready ld1bBi s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (sp : x.rn.toNat = 31) (bad : LdstKit.spBad s.regs = true)
    (active : Forms.Sve.Mask.anyActive
      (pValue (pg x) (Ld1bRegistry.predicateSize (lengthAt s.regs).toNat) s.regs) 8 = true) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
    CntdTerminal (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine ⟨gb10_ld1bBi_active_fault_outcome x s ready phase latch matched sp bad active,?_⟩
  refine gb10_sve_fault_release ld1bBi (encode x) s ready phase latch matched
    (k := finish x) (invalid := false) (binding x) (decode_eq x) ?_
  intro _ t hr hp
  let vl := (lengthAt s.regs).toNat
  have onT : Forms.Sve.Mask.anyActive (pValue (pg x) (Ld1bRegistry.predicateSize vl) t.regs) 8 = true := by
    rw [hr]
    exact active
  obtain ⟨u,p,ur,_,_,eq⟩ := Ld1bRegistry.active_sp_cut x vl t sp onT
  have up := Decode.cycleExecReady_sameRegs (t := u) ur hp
  have mt : MatchesChipFull gb10 u.regs := by rw [ur,hr]; exact matched
  have ub : LdstKit.spBad u.regs = true := by rw [ur,hr]; exact bad
  exact CntdTerminal.transfer ur eq (sve_sp_bad_terminal p u up mt ub)

end IsaWitness.Chip.GB10
end
