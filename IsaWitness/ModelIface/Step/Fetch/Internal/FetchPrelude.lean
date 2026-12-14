/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.Base.Interface.Regime
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchData
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

-- CORE: compose the actual A64 fetch wrapper through the descriptor, step check and read.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std (State)

namespace IsaWitness.Std.UserView
open IsaWitness.Std.Translate.Proof

private theorem alignedPC (s : State) (aligned : s.regs._PC.toNat % 4 = 0) :
    AArch64_CheckPCAlignment () s = .ok () s := by
  unfold AArch64_CheckPCAlignment
  have low : (Sail.BitVec.castWidth (Sail.BitVec.extractLsb s.regs._PC 1 0) : BitVec 2) = 0#2 := by
    apply BitVec.eq_of_toNat_eq
    rw [castWidth_toNat _ rfl, sextract_toNat]
    simpa using aligned
  simp only [Bind.bind, EStateM.bind, IsaWitness.Std.thisInstrAddr_run,
    low, bne_self_eq_false, Bool.false_eq_true, ite_false, Pure.pure, EStateM.pure]

private theorem legalFetch (s : State) (legal : s.regs.PSTATE.IL = 0#1) :
    AArch64_CheckIllegalState () s = .ok () s := by
  have h : Runs (AArch64_CheckIllegalState ()) s (fun _ t => t = s) := by
    unfold AArch64_CheckIllegalState
    refine Runs.bind (Runs.quiet (by unfold undefined_ExceptionRecord; quiet_tac) fun _ => ?_)
    refine Runs.bind (Runs.quiet (Quiet.boolAt _) fun _ => ?_)
    refine Runs.bind (Runs.quiet (Quiet.intAt _) fun _ => ?_)
    refine Runs.bind ⟨s.regs.PSTATE, s, rfl, ?_⟩
    simp only [legal, BitVec.reduceBEq, Bool.false_eq_true, ite_false]
    exact Runs.pure rfl
  obtain ⟨v, t, run, rfl⟩ := h
  cases v
  exact run

/-- The exact A64 fetch wrapper, parameterized by its software-step and memory runs. -/
theorem StepFetch.fetchInstr_of_parts (s : State) (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (created : State) (create : CreateAccDescIFetch () s = .ok acc created)
    (word : BitVec 32) (regs : Regs) (mem : Std.ExtHashMap Nat (BitVec 8))
    (read : Runs (CheckSoftwareStep ())
      { created with regs := Register.BTypeCompatible.set false created.regs }
      (fun _ u => u.regs.PSTATE.nRW = 0#1 ∧ u.regs._PC = s.regs._PC ∧
        Runs (AArch64_MemSingle_read s.regs._PC 4 acc true) u
          (fun w t => w = word ∧ t.regs = regs ∧ t.mem = mem ∧ t.regs.PSTATE.IL = 0#1))) :
    Runs (__FetchInstr s.regs._PC) s
      (fun a t => a = (.__A64, word) ∧ t.regs = regs ∧ t.mem = mem) := by
  unfold __FetchInstr
  refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
  refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
  refine Runs.bind (Runs.quiet (Quiet.boolAt _) fun _ => ?_)
  refine Runs.bind (Runs.quiet (by unfold undefined___InstrEnc; quiet_tac) fun _ => ?_)
  refine Runs.bind (Runs.quiet (Quiet.bv _ _) fun _ => ?_)
  refine Runs.bind ⟨acc, created, create, ?_⟩
  refine Runs.bind ⟨(), _, rfl, ?_⟩
  refine Runs.bind (Runs.mono read fun _ u hu => ?_)
  obtain ⟨a64, pc, memRun⟩ := hu
  refine Runs.bind ⟨u.regs.PSTATE, u, rfl, ?_⟩
  simp only [a64, beq_self_eq_true, ite_true]
  refine Runs.bind ⟨(), u, alignedPC u (by rwa [pc]), ?_⟩
  refine Runs.bind ⟨u.regs._PC, u, rfl, ?_⟩
  rw [pc]
  refine Runs.bind (Runs.mono memRun fun w t hw => ?_)
  obtain ⟨rfl, hregs, hmem, legal⟩ := hw
  exact Runs.bind ⟨(), t, legalFetch t legal, Runs.pure ⟨rfl, hregs, hmem⟩⟩

private theorem afterQuiet {α β : Type} {m : SailM α} {k : α → SailM β} {s : State}
    {P : EStateM.Result (Sail.Error ArmFull.exception) State β → Prop}
    (quiet : Quiet m) (next : ∀ v, P (k v s)) : P ((m >>= k) s) := by
  obtain ⟨v, sourceEq⟩ := quiet s
  rw [IsaWitness.Std.Regime.bind_okS sourceEq]
  exact next v

theorem StepFetch.bind_eq_of_run_eq {α β : Type} {x y : SailM α} {s t : State}
    (eq : x s = y t) (k : α → SailM β) : (x >>= k) s = (y >>= k) t := by
  simp only [bind, EStateM.bind, eq]

theorem StepFetch.fetchInstr_abort_of_parts (s : State) (aligned : s.regs._PC.toNat % 4 = 0)
    (acc : AccessDescriptor) (created : State) (create : CreateAccDescIFetch () s = .ok acc created)
    (Q : AddressDescriptor → State → Prop)
    (read : Runs (CheckSoftwareStep ())
      { created with regs := Register.BTypeCompatible.set false created.regs }
      (fun _ u => u.regs.PSTATE.nRW = 0#1 ∧ u.regs._PC = s.regs._PC ∧
        ∃ (ad : AddressDescriptor) (cut : State) (tail : Unit → SailM (BitVec 32)),
          Q ad cut ∧ AArch64_MemSingle_read s.regs._PC 4 acc true u =
            (AArch64_Abort s.regs._PC ad.fault >>= tail) cut)) :
    ∃ (ad : AddressDescriptor) (cut : State) (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Q ad cut ∧ (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        (AArch64_Abort s.regs._PC ad.fault >>= tail) cut := by
  let stopsAtAbort
      (result : EStateM.Result (Sail.Error ArmFull.exception) State (__InstrEnc × BitVec 32)) :=
    ∃ (ad : AddressDescriptor) (cut : State) (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Q ad cut ∧ result = (AArch64_Abort s.regs._PC ad.fault >>= tail) cut
  change stopsAtAbort ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s)
  unfold __FetchInstr
  refine afterQuiet (P := stopsAtAbort) (Quiet.bv _ _) fun _ => ?_
  refine afterQuiet (P := stopsAtAbort) (Quiet.bv _ _) fun _ => ?_
  refine afterQuiet (P := stopsAtAbort) (Quiet.boolAt _) fun _ => ?_
  refine afterQuiet (P := stopsAtAbort) (by unfold undefined___InstrEnc; quiet_tac) fun _ => ?_
  refine afterQuiet (P := stopsAtAbort) (Quiet.bv _ _) fun _ => ?_
  rw [IsaWitness.Std.Regime.bind_okS create]
  rw [IsaWitness.Std.Regime.bind_okS (show SetBTypeCompatible false created =
    .ok () { created with regs := Register.BTypeCompatible.set false created.regs } from rfl)]
  refine StepFetch.result_after_ok (P := stopsAtAbort) read fun _ u h => ?_
  obtain ⟨a64, pc, ad, cut, tail, item, sourceEq⟩ := h
  rw [IsaWitness.Std.Regime.bind_okS (show readReg Register.PSTATE u = .ok u.regs.PSTATE u from
                                      rfl)]
  simp only [a64, beq_self_eq_true, ite_true]
  rw [IsaWitness.Std.Regime.bind_okS (alignedPC u (by rwa [pc]))]
  rw [IsaWitness.Std.Regime.bind_okS (show PC_read () u = .ok u.regs._PC u from rfl), pc]
  let finish (word : BitVec 32) : SailM (__InstrEnc × BitVec 32) := do
    AArch64_CheckIllegalState ()
    pure (.__A64, word)
  refine ⟨ad, cut, fun token => tail token >>= finish, item, ?_⟩
  simpa only [bind_assoc] using StepFetch.bind_eq_of_run_eq sourceEq finish


end IsaWitness.Std.UserView
