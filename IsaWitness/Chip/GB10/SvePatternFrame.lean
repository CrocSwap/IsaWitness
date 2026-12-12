/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveWordRetires
public import IsaWitness.Chip.GB10.SveRetiredMemory
public import IsaWitness.Chip.GB10.SveRetiredRegs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

/-- Register banks and memory at EL0 return come from the actual decoder success. -/
theorem gb10_sve_pattern_frame {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
      (∃ e, lookup inventory p.key = some e ∧ WordResult e w sX) ∧
      ∃ t u, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
        CycleExecReady t ∧ final.regs.gpr = t.regs.gpr ∧ final.regs._P = t.regs._P ∧
        final.regs._Z = t.regs._Z ∧ final.mem = t.mem ∧ final.tags = t.tags := by
  obtain ⟨obs,drawn,sF,sX,reach,result,t,u,hDec,hPmu,hEnd⟩ :=
    gb10_sve_word_retires H matched aligned view p hp hit ok user
  obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  have phase := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [hDec,cycleOutcomeReady_ok_iff] at phase
  obtain ⟨gpr,pred,vec⟩ := sve_retired_regs phase hPmu hEnd
  exact ⟨obs,drawn,sF,sX,reach,result,t,u,hDec,hPmu,hEnd,phase,gpr,pred,vec,
    sve_retired_memory phase hPmu hEnd⟩

end IsaWitness.Chip.GB10
end
