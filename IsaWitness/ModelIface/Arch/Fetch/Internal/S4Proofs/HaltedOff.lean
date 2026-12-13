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
open ArmFull.Register

namespace IsaWitness.Std.UserView.S4Proofs.HaltedOff

theorem haltedAt_of_off {s : State} (h : Debug.Off s) : haltedAt s.regs = false := by
  obtain ⟨w, hw, -, -, hst⟩ := h.noHalt.edscr
  obtain ⟨t, hrun, -⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply] at hrun
  injection hrun with hw' _
  subst hw'
  have e1 : _EDSCR.get s.regs = s.regs.bank_BitVec_32 Bank_BitVec_32._EDSCR := rfl
  have e2 : MDCCSR_EL0.get s.regs = s.regs.bank_BitVec_64 Bank_BitVec_64.MDCCSR_EL0 := rfl
  rw [e1, e2] at hst
  unfold haltedAt
  rw [e1, e2]
  rcases hst with hst | hst <;> simp [hst]

end IsaWitness.Std.UserView.S4Proofs.HaltedOff
