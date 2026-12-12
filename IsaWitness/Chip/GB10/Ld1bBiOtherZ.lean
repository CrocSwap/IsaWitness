/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiLoadTrace
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open IsaWitness.Std.Forms.Sve.Ld1bBi

theorem gb10_ld1bBi_other_z {real : Type} [SailReal real]
    {base : Nat} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : (s.regs._PC.toNat - base,w) ∈
      [(0xa1ba0,0xa400a020#32),(0xa1ba4,0xa401a421#32),
       (0xa1ca0,0xa400a020#32),(0xa1ca4,0xa401a421#32)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∀ j : Fin 32, j.val ≠ (w.extractLsb' 0 5).toNat →
      final.regs._Z[j] = s.regs._Z[j] := by
  intro j other
  obtain ⟨_,_,sX,_,_,x,res⟩ :=
    gb10_ld1bBi_load_trace H matched aligned view site ok user
  have reach := res.1
  have word := res.2.1
  obtain ⟨value,vec⟩ := res.2.2.2.2.2.1
  obtain ⟨_,_,_,bank⟩ := sve_stage_one_entry H reach aligned view
  rw [← word,field_zt] at other
  have ne : j.val ≠ (zt x).val := other
  rw [vec]
  simp [SimdReg.updateZ,bank,Ne.symm ne]

end IsaWitness.Chip.GB10
end
