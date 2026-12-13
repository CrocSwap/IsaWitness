/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.S1Top

@[expose] public noncomputable section
/-!
# IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames

NEW (SPRINT-90, D807/D808, cycle-design; private to ModelIface.Arch): the v10 lemmas that the fetch
exception entries (`Cycle/Proof/S3FetchExc`) cite and rewrite does not have, stated verbatim as a
Facts class.
-/
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Cycle

open IsaWitness.ModelIface.Arch.Fetch.Internal IsaWitness.ModelIface.ModelFacts
namespace IsaWitness.Std.Exception.Iesb
/-- v10 Cycle/Kit/Receipt/Defs/Transport.lean, verbatim: registers that none of `EntryQ.Reads`
queries read. `fetchEntryFp` is a prefix. -/
def entryInertLocs : List Loc :=
  [.bBool .InGuardedPage, .bBool .«__InstructionStep», .field .BTypeCompatible,
   .field .ShouldAdvanceIT, .field .ShouldAdvanceSS]
end IsaWitness.Std.Exception.Iesb

open IsaWitness.Std.Exception.Iesb

namespace IsaWitness.Std.UserView
set_option autoImplicit false

omit hMF in
/-- Facts restated from v10 (verbatim statements). -/
class _root_.IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Facts [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  receipt_transport : ∀ (X : Footprint) (hX : X.Sublist entryInertLocs)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (hel : el ≠ 0#2) (s e t :
        State)
    (ha64 : s.regs.PSTATE.nRW = 0#1)
    (hregs : X.restore s.regs e.regs = s.regs) (hmem : e.mem = s.mem) (htags : e.tags = s.tags)
    (h : Receipt entrySub el rec ret off e t),
    Receipt { entrySub with spe := entrySub.spe ++ X } el rec ret off s t
  entryInertLocs_eq : entryInertLocs =
  [.bBool .InGuardedPage, .bBool .«__InstructionStep», .field .BTypeCompatible,
   .field .ShouldAdvanceIT, .field .ShouldAdvanceSS]
  fetchEntryFp_restore_cut : ∀ (r : Regs),
    fetchEntryFp.restore r (Register.__InstructionStep.set false (Register.BTypeCompatible.set false
        r)) = r
  fetchEntryFp_restore_igp : ∀ (g : Bool) (r : Regs),
    fetchEntryFp.restore r
      (Register.InGuardedPage.set g (Register.__InstructionStep.set false
          (Register.BTypeCompatible.set false r))) =
      r
  fetchInstr_abort_of_parts : ∀ (s : State) (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (created : State) (create : CreateAccDescIFetch () s = .ok acc created)
    (Q : AddressDescriptor → State → Prop)
    (read : Runs (CheckSoftwareStep ())
      { created with regs := Register.BTypeCompatible.set false created.regs }
      (fun _ u => u.regs.PSTATE.nRW = 0#1 ∧ u.regs._PC = s.regs._PC ∧
        ∃ (ad : AddressDescriptor) (cut : State) (tail : Unit → SailM (BitVec 32)),
          Q ad cut ∧ AArch64_MemSingle_read s.regs._PC 4 acc true u =
            (AArch64_Abort s.regs._PC ad.fault >>= tail) cut)),
    ∃ (ad : AddressDescriptor) (cut : State) (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Q ad cut ∧ (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        (AArch64_Abort s.regs._PC ad.fault >>= tail) cut
  fetchMemory_abort_of_translate : ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : va.toNat % 4 = 0) (tag : acc.tagchecked = false) (Q : AddressDescriptor → State →
        Prop)
    (translateFault : ∀ st, Frame s st →
      ∃ ad u, AArch64_TranslateAddress va acc true 4 st = .ok ad u ∧ IsFault ad = true ∧ Q ad u),
    ∃ (ad : AddressDescriptor) (u : State) (tail : Unit → SailM (BitVec 32)), Q ad u ∧
      AArch64_MemSingle_read va 4 acc true s = (AArch64_Abort va ad.fault >>= tail) u
  ifetchKind : ∀ {acc : AccessDescriptor} (access : accessOf acc true = fetchAccess),
    acc.acctype = .AccessType_IFETCH
  leafBase_abort_inputs : ∀ {t : State} (acc : AccessDescriptor) (result : Result)
    (context : Debug.UserCtx t) (nv2 : featureAt t.regs .FEAT_NV2 = false),
    Debug.UserCtx (leafBase acc result t) ∧ featureAt (leafBase acc result t).regs .FEAT_NV2 = false
        ∧
      (leafBase acc result t).regs._PC = t.regs._PC
  scope_cut : ∀ {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs = cutRegs s) (mem : t.mem = s.mem),
    InScope t va acc c

omit hMF in
/-- D847 OPEN: the S4ExcFrames.Facts fields with no proof in rewrite yet (7 of 9);
the rest are proved in `Arch.Fetch.Internal.S4Proofs` and `S4ExcFrames.Facts` follows
(Arch.Export.S4). -/
class _root_.IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames.Open [hMF :
IsaWitness.ModelIface.ModelFacts.ForArch] : Prop where
  receipt_transport : ∀ (X : Footprint) (hX : X.Sublist entryInertLocs)
    (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (hel : el ≠ 0#2) (s e t :
        State)
    (ha64 : s.regs.PSTATE.nRW = 0#1)
    (hregs : X.restore s.regs e.regs = s.regs) (hmem : e.mem = s.mem) (htags : e.tags = s.tags)
    (h : Receipt entrySub el rec ret off e t),
    Receipt { entrySub with spe := entrySub.spe ++ X } el rec ret off s t
  entryInertLocs_eq : entryInertLocs =
  [.bBool .InGuardedPage, .bBool .«__InstructionStep», .field .BTypeCompatible,
   .field .ShouldAdvanceIT, .field .ShouldAdvanceSS]
  fetchInstr_abort_of_parts : ∀ (s : State) (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (created : State) (create : CreateAccDescIFetch () s = .ok acc created)
    (Q : AddressDescriptor → State → Prop)
    (read : Runs (CheckSoftwareStep ())
      { created with regs := Register.BTypeCompatible.set false created.regs }
      (fun _ u => u.regs.PSTATE.nRW = 0#1 ∧ u.regs._PC = s.regs._PC ∧
        ∃ (ad : AddressDescriptor) (cut : State) (tail : Unit → SailM (BitVec 32)),
          Q ad cut ∧ AArch64_MemSingle_read s.regs._PC 4 acc true u =
            (AArch64_Abort s.regs._PC ad.fault >>= tail) cut)),
    ∃ (ad : AddressDescriptor) (cut : State) (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Q ad cut ∧ (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        (AArch64_Abort s.regs._PC ad.fault >>= tail) cut
  fetchMemory_abort_of_translate : ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : va.toNat % 4 = 0) (tag : acc.tagchecked = false) (Q : AddressDescriptor → State →
        Prop)
    (translateFault : ∀ st, Frame s st →
      ∃ ad u, AArch64_TranslateAddress va acc true 4 st = .ok ad u ∧ IsFault ad = true ∧ Q ad u),
    ∃ (ad : AddressDescriptor) (u : State) (tail : Unit → SailM (BitVec 32)), Q ad u ∧
      AArch64_MemSingle_read va 4 acc true s = (AArch64_Abort va ad.fault >>= tail) u
  ifetchKind : ∀ {acc : AccessDescriptor} (access : accessOf acc true = fetchAccess),
    acc.acctype = .AccessType_IFETCH
  leafBase_abort_inputs : ∀ {t : State} (acc : AccessDescriptor) (result : Result)
    (context : Debug.UserCtx t) (nv2 : featureAt t.regs .FEAT_NV2 = false),
    Debug.UserCtx (leafBase acc result t) ∧ featureAt (leafBase acc result t).regs .FEAT_NV2 = false
        ∧
      (leafBase acc result t).regs._PC = t.regs._PC
  scope_cut : ∀ {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (regs : t.regs = cutRegs s) (mem : t.mem = s.mem),
    InScope t va acc c

end IsaWitness.Std.UserView
