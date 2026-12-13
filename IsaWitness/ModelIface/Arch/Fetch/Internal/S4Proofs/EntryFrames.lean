module
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.EntryAbortRoute.Defs
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.S1Top
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4ExcFrames
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Fetch
public import IsaWitness.ModelIface.Arch.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Mapped

@[expose] public noncomputable section

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Arch.Fetch.Internal IsaWitness.ModelIface.ModelFacts
open IsaWitness.Std.Exception.Iesb
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.UserView.S4Proofs.EntryFrames

theorem fetchEntryFp_restore_cut (r : Regs) :
    fetchEntryFp.restore r
      (Register.__InstructionStep.set false (Register.BTypeCompatible.set false r)) = r := by
  cases r
  simp only [Footprint.restore, fetchEntryFp, List.foldl, Loc.copy, Register.__InstructionStep,
    Register.BTypeCompatible, Regs.ref_Bool, Register.InGuardedPage]
  congr 1
  funext k
  simp only [RegMap.set]
  repeat' split
  all_goals simp_all

theorem fetchEntryFp_restore_igp (g : Bool) (r : Regs) :
    fetchEntryFp.restore r
      (Register.InGuardedPage.set g
        (Register.__InstructionStep.set false (Register.BTypeCompatible.set false r))) =
      r := by
  cases r
  simp only [Footprint.restore, fetchEntryFp, List.foldl, Loc.copy, Register.__InstructionStep,
    Register.BTypeCompatible, Regs.ref_Bool, Register.InGuardedPage]
  congr 1
  funext k
  simp only [RegMap.set]
  repeat' split
  all_goals simp_all

end IsaWitness.Std.UserView.S4Proofs.EntryFrames
