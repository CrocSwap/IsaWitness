/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.Memory.Internal.ExclStoreCU
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedTransferNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedTransferNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
    IsaWitness.Std.Regime
open IsaWitness.Std.LdstKit.ExclStoreCU

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

def exclusiveDescriptorState (s : State) : State := bumpState 4436 (bumpState 4435 s)

def exclusiveAccess (op : MemOp) (acquireRelease tag : Bool) (s : State) : AccessDescriptor :=
  let t := exclusiveDescriptorState s
  accExLDST0 op acquireRelease tag (adDraw t) t.regs

def exclusiveBaseState (s : State) : State :=
  let t := exclusiveDescriptorState s
  skipState (accSites t.regs) (bumpState 769 t)

theorem exclusiveBaseState_regs (s : State) : (exclusiveBaseState s).regs = s.regs := by
  simp only [exclusiveBaseState, exclusiveDescriptorState, skipState_regs, bump_regs]

/-- Either the regular SP/GPR base or the actual overlap-driven UNKNOWN base. -/
def ExclusiveStoreAddress (rn : BitVec 5) (unknown : Bool) (s : State) (va : BitVec 64) (t : State)
    : Prop :=
  if rn.toNat = 31 ∨ unknown = false then SimdMemoryAddress rn s va t
  else
    va = oracleChoiceSource.chooseAt (.bitvector 64) (nextLabel 6 s) s.choiceState ∧ t = bumpState 6
        s

theorem ExclusiveStoreAddress.regs {rn : BitVec 5} {unknown : Bool} {s t : State} {va : BitVec 64}
    (h : ExclusiveStoreAddress rn unknown s va t) : t.regs = s.regs := by
  unfold ExclusiveStoreAddress at h
  split at h
  · exact h.regs
  · rw [h.2, bump_regs]

theorem exclLoadSingleProg_noME (acquire : Bool) (dsz regsize : Nat) (rn rt : BitVec 5) (s : State)
    (stack : LoadStackEntry rn (exclusiveBaseState s))
    (monitor : ∀ va before, SimdMemoryAddress rn (exclusiveBaseState s) va before →
      (∃ t, AArch64_SetExclusiveMonitors va (dbytes dsz) before = .ok () t) ∨
      ∃ t, AArch64_SetExclusiveMonitors va (dbytes dsz) before = .error
          (.User (.Error_ExceptionTaken ())) t)
    (memory : ∀ va before t, SimdMemoryAddress rn (exclusiveBaseState s) va before →
      AArch64_SetExclusiveMonitors va (dbytes dsz) before = .ok () t →
      let access := exclusiveAccess .MemOp_LOAD acquire (rn.toNat != 31) s
      (∃ v final, Mem_read va (dbytes dsz) access t = .ok v final) ∨
      ∃ final, Mem_read va (dbytes dsz) access t = .error (.User (.Error_ExceptionTaken ()))
          final) :
    NoME (exclLoadSingleProg acquire dsz regsize rn rt).run s ∧
      NoSee ((exclLoadSingleProg acquire dsz regsize rn rt).run s) := by
  let access := exclusiveAccess .MemOp_LOAD acquire (rn.toNat != 31) s
  let body := fun va => (.call (fun _ => .mem (.setExclusive va (dbytes dsz))) fun _ =>
    .call (fun _ => .mem (.read va (dbytes dsz) access)) fun d =>
      setX rt (loadVal dsz regsize false (Sail.BitVec.castWidth d))
        (speExtendedTail (exclArBit acquire) 1#1 0#1 true) : Prog)
  have payload va before (atBase : SimdMemoryAddress rn (exclusiveBaseState s) va before) :
      Checked ((body va).run before) := by
    simp only [body, Prog.run_call, Call.run, Mem.Call.run]
    rcases monitor va before atBase with ⟨t, set⟩ | ⟨t, fault⟩
    · simp only [set]
      rcases memory va before t atBase set with ⟨value, after, read⟩ | ⟨after, failed⟩
      · change Mem_read va (dbytes dsz) access t = .ok value after at read
        simp only [read, setX, Prog.run_setRegs]
        obtain ⟨final, sampled⟩ := speExtended_returns (exclArBit acquire) 1#1 0#1 true _
        exact checkedOfOk sampled
      · change Mem_read va (dbytes dsz) access t = .error (.User (.Error_ExceptionTaken ())) after
          at failed
        exact checkedOfTaken (state := after) (by simp only [failed])
    · exact checkedOfTaken (state := t) (by simp only [fault])
  apply noME_noSee_of_checked
  simp only [exclLoadSingleProg, Prog.run_bump, accExLDSTProg, accDescProg_run]
  exact baseProg_checked rn body (exclusiveBaseState s) stack
    (fun sp aligned => payload _ _ (.inl ⟨sp, aligned, rfl, rfl⟩))
    (fun gpr => payload _ _ (.inr ⟨gpr, rfl, rfl⟩))

/-- Premise for the monitor call and the write reached after its successful response. -/
def ExclusiveStorePayload (dsz : Nat) (rn : BitVec 5) (rnUnknown : Bool) (base : State)
    (access : AccessDescriptor) : Prop :=
  ∀ va before, ExclusiveStoreAddress rn rnUnknown base va before →
    ∀ prepared, prepared.regs = before.regs → prepared.mem = before.mem →
      ((∃ b t, AArch64_ExclusiveMonitorsPass va (dbytes dsz) prepared = .ok b t ∧
          Register.SPESampleInFlight.get t.regs = false) ∨
        ∃ t, AArch64_ExclusiveMonitorsPass va (dbytes dsz) prepared = .error
            (.User (.Error_ExceptionTaken ())) t) ∧
      ∀ t (v : BitVec (dbytes dsz * 8)),
        AArch64_ExclusiveMonitorsPass va (dbytes dsz) prepared = .ok true t →
        (∃ final, Mem_set va (dbytes dsz) access v t = .ok () final) ∨
          ∃ final, Mem_set va (dbytes dsz) access v t = .error (.User (.Error_ExceptionTaken ()))
              final

private theorem exclBase_checked {rn : BitVec 5} (unknown : Bool) (k : BitVec 64 → Prog) (s : State)
    (stack : LoadStackEntry rn s)
        (memory : ∀ va t, ExclusiveStoreAddress rn unknown s va t → Checked ((k va).run t)) :
    Checked ((exclBaseProg rn unknown k).run s) := by
  by_cases ordinary : rn.toNat = 31 ∨ unknown = false
  · have exactBase : exclBaseProg rn unknown k = baseProg rn k := by
      rcases ordinary with sp | known
      · simp only [exclBaseProg, sp, ite_true]
      · simp only [exclBaseProg, known, Bool.false_eq_true, ite_false, ite_self]
    rw [exactBase]
    have payload va t (selected : SimdMemoryAddress rn s va t) := memory va t (by
      simpa only [ExclusiveStoreAddress, ite_eq_left ordinary] using selected)
    exact baseProg_checked rn k s stack
      (fun sp aligned => payload _ _ (.inl ⟨sp, aligned, rfl, rfl⟩))
      (fun gpr => payload _ _ (.inr ⟨gpr, rfl, rfl⟩))
  · have gpr : rn.toNat ≠ 31 := fun sp => ordinary (.inl sp)
    have unknownTrue : unknown = true := by cases unknown; exact False.elim (ordinary (.inr rfl));
        rfl
    simp only [exclBaseProg, gpr, unknownTrue, ite_false, ite_true, Prog.run_choose, Undef.run]
    exact memory _ _ (by rw [ExclusiveStoreAddress, ite_eq_right ordinary]; exact ⟨rfl, rfl⟩)

theorem exclStoreSingleProg_noME (release : Bool) (dsz : Nat) (rnUnknown rtUnknown : Bool)
    (rn rs rt : BitVec 5) (s : State)
    (stack : LoadStackEntry rn (exclusiveBaseState s))
    (memory : ExclusiveStorePayload dsz rn rnUnknown (exclusiveBaseState s)
      (exclusiveAccess .MemOp_STORE release (rn.toNat != 31) s)) :
    NoME (exclStoreSingleProg release dsz rnUnknown rtUnknown rn rs rt).run s ∧
      NoSee ((exclStoreSingleProg release dsz rnUnknown rtUnknown rn rs rt).run s) := by
  apply noME_noSee_of_checked
  simp only [exclStoreSingleProg, Prog.run_bump, accExLDSTProg, accDescProg_run]
  refine exclBase_checked rnUnknown _ (exclusiveBaseState s) stack ?_
  intro va before atBase
  have transfer (prepared : State) (value : BitVec dsz) (regs : prepared.regs = before.regs)
      (mem : prepared.mem = before.mem) :
      Checked ((.call (fun _ => .mem (.exclusivePass va (dbytes dsz))) fun pass =>
        if pass then
          .call (fun _ => .mem (.write va (dbytes dsz) (exclusiveAccess .MemOp_STORE release
                                                        (rn.toNat != 31) s)
            (Sail.BitVec.castWidth value))) fun _ =>
            .choose 2887 (.bits 1) fun status =>
              setX rs (Sail.BitVec.zeroExtend status 64)
                (speExtendedTail (exclArBit release) 1#1 0#1 false)
        else speSetDataVATail va (setX rs (Sail.BitVec.zeroExtend 1#1 64)
          (speExtendedTail (exclArBit release) 1#1 0#1 false)) : Prog).run prepared) := by
    obtain ⟨pass, write⟩ := memory va before atBase prepared regs mem
    simp only [Prog.run_call, Call.run, Mem.Call.run]
    rcases pass with ⟨b, t, passed, noSPE⟩ | ⟨t, fault⟩
    · cases b
      · simp only [passed, Bool.false_eq_true, ite_false, speSetDataVATail, Prog.run_test, noSPE,
                   setX, Prog.run_setRegs]
        obtain ⟨final, sampled⟩ := speExtended_returns (exclArBit release) 1#1 0#1 false _
        exact checkedOfOk sampled
      · simp only [passed, ite_true, Prog.run_call, Call.run, Mem.Call.run]
        rcases write t (Sail.BitVec.castWidth value) passed with ⟨u, stored⟩ | ⟨u, failed⟩
        · simp only [stored, Prog.run_choose]
          have valid : (Undef.bits 1).Safe := trivial
          obtain ⟨status, draw⟩ := undef_pure (.bits 1) valid (nextLabel 2887 u) (bumpState 2887 u)
          simp only [draw, setX, Prog.run_setRegs]
          obtain ⟨final, sampled⟩ := speExtended_returns (exclArBit release) 1#1 0#1 false _
          exact checkedOfOk sampled
        · exact checkedOfTaken (state := u) (by simp only [failed])
    · exact checkedOfTaken (state := t) (by simp only [fault])
  cases rtUnknown
  · simp only [Bool.false_eq_true, ite_false, Prog.run_peek]
    exact transfer before _ rfl rfl
  · simp only [ite_true, Prog.run_choose]
    exact transfer _ _ (bump_regs _ _) rfl

/-- Both STXR overlap constraints can return a terminal action or pass an actual draw state. -/
theorem exclusiveCu_selected_noME (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = bti)
    (entry : ∀ t, t.regs = s.regs → TakenBtiEdge t)
    (ordinary : let t := if overlap then bumpState site s else s
      NoME (k overlap).run t ∧ NoSee ((k overlap).run t)) :
    NoME (cuStep site overlap bti k).run s ∧ NoSee ((cuStep site overlap bti k).run s) := by
  cases overlap
  · exact ordinary
  · let after := bumpState site s
    have isBti : featureAt after.regs .FEAT_BTI = bti := (bump_regs site s) ▸ feature
    let choice : Undef Int := .range 0 2
    have valid : choice.Safe := by change (0 : Int) ≤ 2; decide
    obtain ⟨rank, draw⟩ := undef_pure choice valid (nextLabel site s) after
    let selected := match pairAction rank with
      | .stop => EodCases.eodW bti (.raise fun _ => .Error_ExceptionTaken ())
      | .undefined => EodCases.eodW bti (.raise fun _ => .Error_Undefined ())
      | .transfer unknown => k unknown
    have result : (cuStep site true bti k).run s = selected.run after := by
      simp only [cuStep, ite_true, Prog.run_choose]
      rw [show (Undef.range 0 2) = choice from rfl, draw]
      rfl
    refine outcomes_of_eq result ?_
    dsimp only [selected]
    split
    · exact eodProgram_noME bti (.raise fun _ => .Error_ExceptionTaken ()) after isBti
        (entry after (bump_regs _ _)) (fun _ => noME_noSee_of_checked (by rfl))
    · exact eodProgram_noME bti (.raise fun _ => .Error_Undefined ()) after isBti
        (entry after (bump_regs _ _)) (fun _ => noME_noSee_of_checked (by rfl))
    · rename_i unknown picked
      have actual : unknown = true := by
        unfold pairAction at picked
        split at picked
        · cases picked
        · split at picked <;> cases picked
          rfl
      subst unknown
      exact ordinary

theorem exclusiveCu_noME (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = bti)
    (entry : ∀ t, t.regs = s.regs → TakenBtiEdge t)
    (ordinary : ∀ unknown : Bool, let t := if overlap then bumpState site s else s
      NoME (k unknown).run t ∧ NoSee ((k unknown).run t)) :
    NoME (cuStep site overlap bti k).run s ∧ NoSee ((cuStep site overlap bti k).run s) :=
  exclusiveCu_selected_noME site overlap bti k s feature entry (ordinary overlap)

end IsaWitness.Std.UserView.Decode
end
