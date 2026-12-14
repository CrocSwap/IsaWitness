/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.AtomicMemoryNoME

/-!
# S3 V2 `callSub` Step-layer exclusive monitor calls (`exclusivePass`, `setExclusive`, D1029)

Ports v10 `S3ExclusiveCall.lean` with abstract `{Inv Done : State → Prop}` callbacks so
`Cycle/Proof/S3V2/CallSub.lean` instantiates `Inv := ExecInvW W sX`, `Done := ExcTakenDone W sX`
with zero `ArmFull` unfolding (C9).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem.Store.Atomic IsaWitness.Std.Mem.ExclusiveMonitor
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3CallSub
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

abbrev monitorSetState (s : State) : State :=
  { s with regs := Register.__ExclusiveMonitorSet.set true s.regs }

abbrev monitorAccess (op : MemOp) (s : State) : AccessDescriptor :=
  accExLDST0 op false false (adDraw s) s.regs

private theorem monitorCheck_step {Inv Done : State → Prop} {u : State}
    {va : BitVec 64} {n : Nat} {op : MemOp} {c : Translate.Cfg} {α : Type}
    {next : AddressDescriptor → SailM α}
    (scope : Translate.InScope u va (monitorAccess op u) c)
    (memory : MemPremises u) (security : SecurityEncodingValid u.regs) (bound : n ≤ 16)
    (hAlign : ∀ (before : State),
      before.regs = u.regs → before.mem = u.mem → before.tags = u.tags →
      ∃ final, (AlignmentFault (monitorAccess op u) >>= AArch64_Abort va) before =
        .error (.User (.Error_ExceptionTaken ())) final ∧ Done final)
    (kNext : ∀ (ad : AddressDescriptor) (u' : State) (alt : Translate.Alt),
      alt ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf (monitorAccess op u) (IsAligned__1 va n)) va).alts →
      u'.regs = u.regs → u'.mem = Translate.applyUpdate c.ee u.mem alt.update →
      u'.tags = u.tags →
      (IsFault ad = true →
        Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = monitorAccess op u) →
      (∃ v t, next ad u' = .ok v t ∧ Inv t) ∨
      (∃ final, next ad u' = .error (.User (.Error_ExceptionTaken ())) final ∧ Done final)) :
    (∃ v t, addressCheck op va n next u = .ok v t ∧ Inv t) ∨
    (∃ final, addressCheck op va n next u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) := by
  let acc := monitorAccess op u
  have gpr : acc.acctype = .AccessType_GPR := rfl
  have noLs64 : acc.ls64 = false := rfl
  have notFetch : (acc.acctype == .AccessType_IFETCH) = false := rfl
  unfold addressCheck
  have mk := createAccDescExLDST_run op false false u scope.execEL0 scope.noA32 scope.aa64el0
    security scope.aarch64
  simp only [bind, EStateM.bind, mk]
  let prepared := skipState (accSites u.regs) (bumpState 769 u)
  have frame : Frame u prepared := (Store.frame_bump 769 u).trans (frame_skip _ _)
  obtain ⟨fault, cut, hgate, _, effect⟩ := exclusiveAtomicAlignment_run (va := va) (n := n)
    scope.execEL0 scope.noA32 scope.aa64el0 memory gpr rfl noLs64 rfl bound frame
  have atCut := frame.trans effect
  change (∃ v t, EStateM.bind (if (!IsAligned__1 va ↑n) = true then
      AArch64_UnalignedAccessFaults acc va ↑n else pure false) _ prepared = .ok v t ∧ Inv t) ∨
    (∃ final, EStateM.bind (if (!IsAligned__1 va ↑n) = true then
      AArch64_UnalignedAccessFaults acc va ↑n else pure false) _ prepared =
      .error (.User (.Error_ExceptionTaken ())) final ∧ Done final)
  rw [EStateM.bind, hgate]
  cases fault
  · simp only [Bool.false_eq_true, ite_false]
    have atTranslation := inScope_same_regs_mem scope atCut.1 atCut.2.1
    obtain ⟨ad, u', translated, alt, member, _, _, walk, _, faultABI⟩ :=
      translateAddress_with_fault_shape atTranslation (IsAligned__1 va n) n
    have base : leafBase acc (translate c (memOf cut) (accessOf acc (IsAligned__1 va n)) va) cut =
        cut := by
      unfold leafBase
      split
      · exact regsAt_data notFetch _ _
      · rfl
    rw [base] at walk
    have hbytes : memOf cut = memOf u := by unfold memOf; rw [atCut.2.1]
    have member' : alt ∈ (translate c (memOf u) (accessOf acc (IsAligned__1 va n)) va).alts := by
      simpa only [hbytes] using member
    dsimp only [acc, monitorAccess] at translated
    simp only [EStateM.bind, translated]
    exact kNext ad u' alt member' (walk.1.trans atCut.1) (by rw [walk.2.1, atCut.2.1])
      (walk.2.2.2.2.2.2.trans atCut.2.2.2.2.2.2) faultABI
  · simp only [ite_true]
    obtain ⟨final, hAb, hDone⟩ := hAlign cut atCut.1 atCut.2.1 atCut.2.2.2.2.2.2
    right
    refine ⟨final, ?_, hDone⟩
    change EStateM.bind (AlignmentFault acc >>= AArch64_Abort va) _ cut = _
    rw [EStateM.bind, hAb]

/-- Step-layer `AArch64_ExclusiveMonitorsPass va n u`. -/
theorem exclusivePass_step {Inv Done : State → Prop} {u : State}
    {va : BitVec 64} {n : Nat} {c : Translate.Cfg}
    (scope : Translate.InScope u va (monitorAccess .MemOp_STORE u) c)
    (memory : MemPremises u) (security : SecurityEncodingValid u.regs) (bound : n ≤ 16)
    (hUpd : ∀ (u' : State) (alt : Translate.Alt),
      alt ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf (monitorAccess .MemOp_STORE u) (IsAligned__1 va n)) va).alts →
      u'.regs = u.regs → u'.mem = Translate.applyUpdate c.ee u.mem alt.update →
      u'.tags = u.tags → Inv u')
    (hAlign : ∀ (before : State),
      before.regs = u.regs → before.mem = u.mem → before.tags = u.tags →
      ∃ final, (AlignmentFault (monitorAccess .MemOp_STORE u) >>= AArch64_Abort va) before =
        .error (.User (.Error_ExceptionTaken ())) final ∧ Done final)
    (hAbort : ∀ (u' : State) (alt : Translate.Alt) (fault : FaultRecord),
      alt ∈ (Translate.translate c (Translate.memOf u)
        (Translate.accessOf (monitorAccess .MemOp_STORE u) (IsAligned__1 va n)) va).alts →
      u'.regs = u.regs → u'.mem = Translate.applyUpdate c.ee u.mem alt.update →
      u'.tags = u.tags →
      Exception.TranslationFaultShape fault → fault.access = monitorAccess .MemOp_STORE u →
      ∃ final, AArch64_Abort va fault u' =
        .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) :
    (∃ v t, AArch64_ExclusiveMonitorsPass va n u = .ok v t ∧ Inv t) ∨
    (∃ final, AArch64_ExclusiveMonitorsPass va n u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) := by
  rw [exclusiveMonitorsPass_run]
  refine monitorCheck_step scope memory security bound hAlign ?_
  intro ad u' alt member hr hm ht faultABI
  cases hF : IsFault ad
  · simp only [Bool.false_eq_true, ite_false]
    rw [passAt_run]
    dsimp only
    left
    by_cases enabled : (oracleChoiceSource.chooseAt .bool (nextLabel 1680 u') u'.choiceState &&
        ad.memattrs.shareability != .Shareability_NSH) = true
    · rw [ite_eq_left enabled]
      exact ⟨_, _, rfl, hUpd _ alt member hr hm ht⟩
    · rw [ite_eq_right enabled]
      exact ⟨_, _, rfl, hUpd _ alt member hr hm ht⟩
  · simp only [ite_true]
    obtain ⟨shape, access⟩ := faultABI hF
    obtain ⟨final, taken, hDone⟩ := hAbort u' alt ad.fault member hr hm ht shape access
    right
    exact ⟨final, by simp only [bind, EStateM.bind, taken], hDone⟩

/-- Step-layer `AArch64_SetExclusiveMonitors va n u`. -/
theorem setExclusive_step {Inv Done : State → Prop} {u : State}
    {va : BitVec 64} {n : Nat} {c : Translate.Cfg}
    (scope : Translate.InScope (monitorSetState u) va
      (monitorAccess .MemOp_LOAD (monitorSetState u)) c)
    (memory : MemPremises (monitorSetState u))
    (security : SecurityEncodingValid (monitorSetState u).regs) (bound : n ≤ 16)
    (hUpd : ∀ (u' : State) (alt : Translate.Alt),
      alt ∈ (Translate.translate c (Translate.memOf (monitorSetState u))
        (Translate.accessOf (monitorAccess .MemOp_LOAD (monitorSetState u))
          (IsAligned__1 va n)) va).alts →
      u'.regs = (monitorSetState u).regs →
      u'.mem = Translate.applyUpdate c.ee (monitorSetState u).mem alt.update →
      u'.tags = (monitorSetState u).tags → Inv u')
    (hAlign : ∀ (before : State),
      before.regs = (monitorSetState u).regs → before.mem = (monitorSetState u).mem →
      before.tags = (monitorSetState u).tags →
      ∃ final, (AlignmentFault (monitorAccess .MemOp_LOAD (monitorSetState u)) >>=
        AArch64_Abort va) before =
        .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) :
    (∃ v t, AArch64_SetExclusiveMonitors va n u = .ok v t ∧ Inv t) ∨
    (∃ final, AArch64_SetExclusiveMonitors va n u =
      .error (.User (.Error_ExceptionTaken ())) final ∧ Done final) := by
  rw [setExclusiveMonitors_run, setMonitor]
  have wrote : writeReg Register.__ExclusiveMonitorSet true u = .ok () (monitorSetState u) := rfl
  simp only [bind, EStateM.bind, wrote]
  refine monitorCheck_step scope memory security bound hAlign ?_
  intro _ u' alt member hr hm ht _
  exact Or.inl ⟨(), u', rfl, hUpd u' alt member hr hm ht⟩

end IsaWitness.ModelIface.Step.S3CallSub
