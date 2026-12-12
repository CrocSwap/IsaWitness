/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternAbort
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

/-- An undefined instruction preserves the fetch-updated memory through
decoder failure and the actual entry into the handler. -/
theorem gb10_sve_pattern_undefined_memory {real : Type} [SailReal real]
    {w : BitVec 32} {s sF sX z final : State}
    {drawn : __InstrEnc × BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (reach : ReachExec s sF sX drawn w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
      .error (.User (.Error_Undefined ())) z)
    (entry : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) final) :
    final.mem = z.mem ∧ z.mem = sX.mem ∧
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      final.mem = applyUpdate c.ee s.mem u := by
  have same : z.mem = sX.mem := by
    apply Classical.byContradiction
    intro changed
    have taken := (gb10_sve_pattern_abort H matched reach p hp hit bad changed).1
    cases taken
  obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨_,_,_,hm,_,_,_,receipt,_⟩ := gb10_sve_undefined_trace H reach mem q eq matched bad entry
  obtain ⟨_,_,_,_,_,_,_,_,_,m,_⟩ := receipt
  obtain ⟨⟨pa,u,translated,first⟩,_⟩ := sve_stage_one_entry H reach aligned view
  exact ⟨m.trans hm,same,pa,u,translated,(m.trans hm).trans (same.trans first)⟩

end IsaWitness.Chip.GB10
end
