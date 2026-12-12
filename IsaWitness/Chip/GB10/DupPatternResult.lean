/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Chip.GB10.DupPatternValue
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
public import IsaWitness.Chip.GB10.SveStageOneEntry
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.SimdLengthQuery.Defs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate
set_option maxRecDepth 14000

open IsaWitness.Std.Forms.Sve.Dup IsaWitness.Std.SimdLength
set_option maxHeartbeats 2000000

/-- The retired DUP uses the pre-fetch operand, vector length and old Z value.
Register 31 supplies SP_EL0. The two model draws remain explicit. -/
theorem gb10_dup_pattern_result {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& dup.mask = dup.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    final.regs._PC = s.regs._PC + 4#64 ∧
    ∃ x : Fields, encode x = w ∧
      let vl := (lengthAt s.regs).toNat
      ∃ (init : BitVec vl) (b : Bool),
        final.regs._Z[destination x] = SimdReg.updatedZValue s.regs._Z[destination x]
          (Forms.Sve.Fill.fill (Sail.Int.toNatChecked (Int.ediv vl (width x)))
            (fun _ => element (width x) (operand x.rn s.regs)) init) vl b := by
  let p : Pattern model := ⟨dupKey,dup⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  refine ⟨gb10_sve_pattern_next H matched aligned view p hp hit ok user,?_⟩
  obtain ⟨_,_,_,sX,reach,_,t,_,dec,_,_,_,_,_,vec,_⟩ :=
    gb10_sve_pattern_frame H matched aligned view p hp hit ok user
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready dup (by decide +kernel) rfl H reach
  rw [← eq] at dec
  obtain ⟨x,word,value⟩ := gb10_dup_pattern_value q sX sel ready phase inv.1.1.2.1.2
    (sve_fetch_match H reach matched) inv t dec
  obtain ⟨_,gpr,_,zs⟩ := sve_stage_one_entry H reach aligned view
  have sp : sX.regs.SP_EL0 = s.regs.SP_EL0 :=
    SveFetchExample.setup_field (fun r => r.SP_EL0)
      ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl,fun _ _ => rfl⟩ (fun _ => rfl) H reach
  have arg : operand x.rn sX.regs = operand x.rn s.regs := by
    unfold operand
    rw [sp,gpr]
  refine ⟨x,word.trans eq,?_⟩
  rw [vec]
  rw [SveFetchExample.length_frame H reach,zs,arg] at value
  exact value

end IsaWitness.Chip.GB10
end
