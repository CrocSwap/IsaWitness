/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveObservedNone
import all IsaWitness.Std.UserView.Frame.Internal.BttCycle
import all IsaWitness.Std.UserView.CycleBttAssemblyDefs
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Btt IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate
set_option autoImplicit false

/-- For any of the eight masks the cycle returns without reset. The source word
observer distinguishes preemption from actual execution of the matched word. -/
theorem gb10_sve_word_cycle {real : Type} [SailReal real]
    {w : BitVec 32} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      BttNotReset final.regs ∧
      ((cycleA64Word s = none ∧ ∃ req, cycleDraws s = .ok req s ∧
          TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) final) ∨
       (cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
         (∃ e, lookup inventory p.key = some e ∧ WordResult e w sX) ∧
         SveRetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn sX final)) := by
  obtain ⟨req,t,draw,poll | taken⟩ := gb10_sve_poll H matched
  · have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
    have obs := (sve_observed_view H draw poll aligned w).2 view
    obtain ⟨drawn,sF,sX,reach⟩ := sve_observed_reach H obs
    obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
    obtain ⟨final,ok,outcome⟩ := gb10_sve_top_outcome (real := real) H reach mem q eq matched
    obtain ⟨⟨key,hk,result⟩,_⟩ := gb10_sve_top_complete (real := real) H reach mem q eq matched
    have same := Option.some.inj (hk.symm.trans sel)
    have kept := gb10_sve_top_btt (real := real) H reach mem q eq matched H.hnoReset
    rw [ok] at kept
    exact ⟨final,ok,kept,.inr ⟨obs,drawn,sF,sX,reach,same ▸ result,outcome⟩⟩
  · have kept := toKeeps (tpiK req) s H.hnoReset
    rw [taken] at kept
    exact ⟨t,topLevel_eq_interruptEntry H.ready.cfg.debugOff draw taken,kept,
      .inl ⟨sve_taken_no_word H draw taken,req,draw,taken⟩⟩

end IsaWitness.Chip.GB10
end
