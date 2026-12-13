/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.Fetch
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.FetchPrelude
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Frames
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof FetchCongr
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

theorem actualFetchAbortCut (s : IsaWitness.Std.State) (scope : FetchScopeNS s) (c : Cfg)
    (config : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (context : Debug.UserCtx s) (nv2Off : featureAt s.regs .FEAT_NV2 = false) :
    ∃ (ad : AddressDescriptor) (beforeAbort : State)
      (tail : Unit → SailM (__InstrEnc × BitVec 32)),
      Exception.TranslationFaultShape ad.fault ∧ ad.fault.access.acctype = .AccessType_IFETCH ∧
      Debug.UserCtx beforeAbort ∧ ∃ gp,
        beforeAbort.regs = fetchAbortRegs s gp ∧
        (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
          (AArch64_Abort s.regs._PC ad.fault >>= tail) beforeAbort := by
  obtain ⟨acc, actualCfg, descriptor, initialScope⟩ := scope.scope
  have sameCfg := Option.some.inj (initialScope.cfg.symm.trans config)
  subst actualCfg
  obtain ⟨actualAcc, created, create, hacc, descFrame, fetch, tag, _⟩ := ifetchAcc_run descriptor
  subst actualAcc
  obtain ⟨valid, nonsecure⟩ := scope_security initialScope
  let afterBit : State := { created with regs := Register.BTypeCompatible.set false created.regs }
  have regsBit : afterBit.regs = Register.BTypeCompatible.set false s.regs := by
    dsimp only [afterBit]
    rw [descFrame.1]
  have step := checkSoftwareStep_off afterBit
    (by rw [regsBit]; exact scope.el0)
    (by rw [regsBit]; exact initialScope.noA32)
    (by rw [regsBit]; exact valid)
    (by rw [regsBit]; exact nonsecure)
    (by rw [regsBit]; exact scope.softwareStepOff)
  let Q (ad : AddressDescriptor) (t : State) :=
    Exception.TranslationFaultShape ad.fault ∧ ad.fault.access.acctype = .AccessType_IFETCH ∧
      Debug.UserCtx t ∧ featureAt t.regs .FEAT_NV2 = false ∧ t.regs._PC = s.regs._PC ∧
      ∃ gp, t.regs = fetchAbortRegs s gp
  have read := Runs.mono step fun _ afterStep frame => show
    afterStep.regs.PSTATE.nRW = 0#1 ∧ afterStep.regs._PC = s.regs._PC ∧
    (∃ (ad : AddressDescriptor) (cut : State) (tail : Unit → SailM (BitVec 32)),
      Q ad cut ∧ AArch64_MemSingle_read s.regs._PC 4 acc true afterStep =
        (AArch64_Abort s.regs._PC ad.fault >>= tail) cut) from by
    have regsCut : afterStep.regs = cutRegs s := by
      rw [frame.1, cutRegs]
      exact congrArg (Register.__InstructionStep.set false) regsBit
    have memCut : afterStep.mem = s.mem := frame.2.1.trans descFrame.2.1
    refine ⟨by rw [regsCut]; exact scope.aarch64, by rw [regsCut]; rfl, ?_⟩
    apply fetchMemory_abort_of_translate _ _ _ scope.aligned tag Q
    intro atTranslate frame
    have atRegs : atTranslate.regs = cutRegs s := frame.1.trans regsCut
    have atMem : atTranslate.mem = s.mem := frame.2.1.trans memCut
    have cut := scope_cut initialScope atRegs atMem
    obtain ⟨ad, t, translated, alt, member, _, agree, walk, _, shape⟩ :=
      Exception.translateAddress_with_fault_shape cut true 4
    have raw : memOf atTranslate = memOf s := by unfold memOf; rw [atMem]
    obtain ⟨kind, level, outcome⟩ := allFaults alt (by simpa only [raw, fetch] using member)
    rw [outcome] at agree
    simp only [Agrees] at agree
    have fault : IsFault ad = true := by
      rw [IsFault, agree.2.1]
      cases kind <;> rfl
    have out := shape fault
    obtain ⟨ctxLeaf, nv2Leaf, pcLeaf⟩ := leafBase_abort_inputs acc
      (translate c (memOf atTranslate) (accessOf acc true) s.regs._PC)
      (userCtx_cutRegs context atRegs) (by rw [atRegs]; exact nv2Off)
    refine ⟨ad, t, translated, fault, out.1, (by rw [out.2]; exact ifetchKind fetch),
      Exception.userCtx_congr ctxLeaf walk.1, walk.1.symm ▸ nv2Leaf,
      (congrArg (fun r : Regs => r._PC) walk.1).trans (pcLeaf.trans (by rw [atRegs]; rfl)),
      ?_⟩
    rw [walk.1]
    unfold leafBase
    split
    · unfold regsAt
      split
      · unfold igp
        rw [atRegs]
        exact ⟨some _, rfl⟩
      · rw [atRegs]
        exact ⟨none, rfl⟩
    · rw [atRegs]
      exact ⟨none, rfl⟩
  obtain ⟨ad, beforeAbort, tail, facts, fetchEq⟩ :=
    fetchInstr_abort_of_parts s scope.aligned acc created create Q read
  obtain ⟨shape, access, ctx, _, _, gp, regs⟩ := facts
  exact ⟨ad, beforeAbort, tail, shape, access, ctx, gp, regs, fetchEq⟩

end IsaWitness.Std.UserView
