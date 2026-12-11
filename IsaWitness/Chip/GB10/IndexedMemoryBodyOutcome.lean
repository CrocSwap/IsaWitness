/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.Std.Kit.LoadStore.WbDecode
import IsaWitness.Std.Base.Draw

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64 writeX64)

open IsaWitness.Std.UserView.Decode
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The decoder may also raise Undefined while the cycle is still in its execution phase. -/
def MemoryDecodeOutcome {α : Type} (normal : State → Prop)
    (result : EStateM.Result (Sail.Error exception) State α) : Prop :=
  MemoryBodyOutcome normal result ∨ ∃ t, result = .error (.User (.Error_Undefined ())) t ∧ normal t

theorem MemoryDecodeOutcome.checked {α : Type} {I : State → Prop}
    {action : SailM α} {s : State} (h : MemoryDecodeOutcome I (action s)) :
    AvoidsSErrorAt action s ∧ NoSee (action s) ∧ CycleOutcomeReady I CycleEpilogueReady (action s) := by
  rcases h with returned | ⟨t, undefined, ready⟩
  · exact returned.checked
  · exact cycleDecodeOutcome_of_undefined undefined ready

theorem MemoryDecodeOutcome.strengthen {α : Type} {I Extra : State → Prop}
    {result : EStateM.Result (Sail.Error exception) State α} (h : MemoryDecodeOutcome I result)
    (extra : ∀ t, (∃ v, result = .ok v t) ∨ result = .error (.User (.Error_Undefined ())) t → Extra t) :
    MemoryDecodeOutcome (fun t => I t ∧ Extra t) result := by
  rcases h with body | ⟨t, undefined, ready⟩
  · exact .inl (body.strengthen (fun v t returned => extra t (.inl ⟨v, returned⟩)))
  · exact .inr ⟨t, undefined, ready, extra t (.inr undefined)⟩

private theorem wbTail_memoryOutcome (rn : BitVec 5) (wb unknown : Bool) (address : BitVec 64)
    (s : State) (phase : CycleExecReady s) (noSPE : Register.SPESampleInFlight.get s.regs = false) :
    MemoryBodyOutcome CycleExecReady ((wbTail rn wb unknown address).run s) := by
  have sample (t : State) (ready : CycleExecReady t) (quiet : Register.SPESampleInFlight.get t.regs = false) :
      MemoryBodyOutcome CycleExecReady (speTail.run t) := by
    simp only [speTail, Prog.run_test, quiet, Bool.false_eq_true, ite_false, Prog.run_done]
    exact .inl ⟨(), t, rfl, ready⟩
  have write (value : BitVec 64) (t : State) (ready : CycleExecReady t)
      (quiet : Register.SPESampleInFlight.get t.regs = false) :
      MemoryBodyOutcome CycleExecReady ((setBase rn value speTail).run t) := by
    unfold setBase
    split
    · simp only [setSP, Prog.run_setRegs]
      exact sample _ (cycleExecReady_writeSP_EL0 t value ready) quiet
    · simp only [setX, Prog.run_setRegs]
      apply sample _ (cycleExecReady_writeX64 t ready rn value)
      change Register.SPESampleInFlight.get (writeX64 rn value t.regs) = false
      unfold writeX64
      split <;> exact quiet
  cases wb
  · exact sample s phase noSPE
  cases unknown
  · exact write address s phase noSPE
  · simp only [wbTail, ite_true, Prog.run_choose]
    let drawType := Undef.bits (Sail.Int.toNatChecked ((64 : Nat) : Int))
    obtain ⟨v, draw⟩ := undef_pure drawType (by trivial) (nextLabel 6 s) (bumpState 6 s)
    rw [show (Undef.bits (Sail.Int.toNatChecked ((64 : Nat) : Int))) = drawType from rfl, draw]
    exact write (Sail.BitVec.castWidth v) (bumpState 6 s) (cycleExecReady_sameRegs (bump_regs 6 s) phase) noSPE

theorem indexLoadProg_memoryOutcome {s : State} (first second : Nat) (dsz regsz : Nat) (signed : Bool)
    (rn rt : BitVec 5) (offset : BitVec 64) (post wb wbUnknown tag : Bool) (phase : CycleExecReady s)
    (check : rn.toNat = 31 → spBad (loadBaseState first second s).regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState (loadBaseState first second s)) =
        .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (memory : ∀ va before, SimdMemoryAddress rn (loadBaseState first second s) va before →
      Register.SPESampleInFlight.get before.regs = false ∧
        MemoryTransferOutcome (Mem_read (if post then va else va + offset) (dbytes dsz)
          (loadAccess first second tag s)) before CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady
      ((loadProg first second dsz regsz signed rn rt offset post wb wbUnknown tag).run s) := by
  simp only [loadProg, Prog.run_bump, accGPRProg_run]
  refine baseProg_memoryOutcome rn _ (loadBaseState first second s) check ?_
  intro va before selected
  have beforeRegs := selected.regs.trans (loadBaseState_regs first second s)
  obtain ⟨noSPE, payload⟩ := memory va before selected
  simp only [Prog.run_call, IsaWitness.Std.Call.run, Mem.Call.run]
  rcases payload with ⟨value, t, read, regs⟩ | ⟨t, failed, ready⟩
  · let result := loadVal dsz regsz signed (Sail.BitVec.castWidth value)
    have next := cycleExecReady_writeX64 t (cycleExecReady_sameRegs (regs.trans beforeRegs) phase) rt result
    have sampling : Register.SPESampleInFlight.get (writeX64 rt result t.regs) = false := by
      unfold writeX64
      split <;> exact (regs ▸ noSPE)
    simp only [loadAccess, loadDescriptorState] at read
    simp only [read, setX, Prog.run_setRegs]
    exact wbTail_memoryOutcome rn wb wbUnknown (va + offset) _ next sampling
  · simp only [loadAccess, loadDescriptorState] at failed
    exact .inr ⟨t, by simp only [failed], ready⟩

set_option maxHeartbeats 1200000 in
theorem indexStoreProg_memoryOutcome {s : State} (first second : Nat) (dsz : Nat)
    (rn rt : BitVec 5) (offset : BitVec 64) (post wb rtUnknown tag : Bool) (phase : CycleExecReady s)
    (check : rn.toNat = 31 → spBad (loadBaseState first second s).regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState (loadBaseState first second s)) =
        .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (memory : ∀ va before, SimdMemoryAddress rn (loadBaseState first second s) va before →
      let atWrite := if rtUnknown then bumpState 6 before else before
      Register.SPESampleInFlight.get atWrite.regs = false ∧
        ∀ value, MemoryTransferOutcome (Mem_set (if post then va else va + offset) (dbytes dsz)
          (storeAccess first second tag s) value) atWrite CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady
      ((storeProg first second dsz rn rt offset post wb false rtUnknown tag).run s) := by
  simp only [storeProg, Prog.run_bump, accGPRProg_run]
  refine baseProg_memoryOutcome rn _ (loadBaseState first second s) check ?_
  intro va before selected
  have beforeRegs := selected.regs.trans (loadBaseState_regs first second s)
  let atWrite := if rtUnknown then bumpState 6 before else before
  have atWriteRegs : atWrite.regs = s.regs := by dsimp only [atWrite]; split <;> exact beforeRegs
  obtain ⟨noSPE, transfer⟩ := memory va before selected
  have tail (data : BitVec dsz) :
      MemoryBodyOutcome CycleExecReady ((.call (fun _ =>
        .mem (.write (if post then va else va + offset) (dbytes dsz) (storeAccess first second tag s)
          (Sail.BitVec.castWidth data))) fun _ => wbTail rn wb false (va + offset) : Prog).run atWrite) := by
    simp only [Prog.run_call, IsaWitness.Std.Call.run, Mem.Call.run]
    rcases transfer (Sail.BitVec.castWidth data) with ⟨u, t, written, regs⟩ | ⟨t, failed, ready⟩
    · cases u
      change Mem_set (if post then va else va + offset) (dbytes dsz) (storeAccess first second tag s)
        (Sail.BitVec.castWidth data) atWrite = .ok () t at written
      simp only [written]
      exact wbTail_memoryOutcome rn wb false (va + offset) t
        (cycleExecReady_sameRegs (regs.trans atWriteRegs) phase) (regs ▸ noSPE)
    · change Mem_set (if post then va else va + offset) (dbytes dsz) (storeAccess first second tag s)
        (Sail.BitVec.castWidth data) atWrite = .error (.User (.Error_ExceptionTaken ())) t at failed
      exact .inr ⟨t, by simp only [failed], ready⟩
  cases rtUnknown
  · simp only [storeDataProg, Bool.false_eq_true, ite_false, Prog.run_peek]
    simpa only [storeAccess, loadDescriptorState, atWrite, Bool.false_eq_true, ite_false] using tail (storeData dsz rt before.regs)
  · simp only [storeDataProg, ite_true, Prog.run_choose]
    have valid : (Undef.bits (Sail.Int.toNatChecked (dsz : Int))).Safe := by trivial
    obtain ⟨v, draw⟩ := undef_pure _ valid (nextLabel 6 before) (bumpState 6 before)
    simp only [draw]
    simpa only [storeAccess, loadDescriptorState, atWrite, ite_true] using tail (Sail.BitVec.castWidth v)


theorem eodProgram_memoryOutcome (bti : Bool) (p : Prog) (s : State)
    (taken : featureAt s.regs .FEAT_BTI = true → btiFault s = true →
      ∃ t, AArch64_BranchTargetException (pcBits s) s = .error (.User (.Error_ExceptionTaken ())) t ∧
        CycleEpilogueReady t)
    (feature : featureAt s.regs .FEAT_BTI = bti)
    (ordinary : bti = false ∨ btiFault s = false → MemoryDecodeOutcome CycleExecReady (p.run s)) :
    MemoryDecodeOutcome CycleExecReady ((EodCases.eodW bti p).run s) := by
  cases bti
  · exact ordinary (.inl rfl)
  · cases fault : btiFault s
    · simpa only [EodCases.eodW, ite_true, Prog.run_test, fault, Bool.false_eq_true, ite_false] using
        ordinary (.inr fault)
    · obtain ⟨t, stopped, ready⟩ := taken feature fault
      simp only [EodCases.eodW, ite_true, Prog.run_test, fault, EodCases.bteCall, Prog.run_call, IsaWitness.Std.Call.run, Exc.run, stopped]
      exact .inl (.inr ⟨t, rfl, ready⟩)

theorem loadIndexOverlap_memoryOutcome (b overlap : Bool) (body : Bool → Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = b)
    (phase : CycleExecReady s)
    (taken : let cut := indexedEodState 1208 overlap s
      featureAt cut.regs .FEAT_BTI = true → btiFault cut = true →
        ∃ t, AArch64_BranchTargetException (pcBits cut) cut = .error (.User (.Error_ExceptionTaken ())) t ∧
          CycleEpilogueReady t)
    (ordinary : ∀ wb wbU, let cut := indexedEodState 1208 overlap s
      b = false ∨ btiFault cut = false → MemoryBodyOutcome CycleExecReady ((body wb wbU).run cut)) :
    MemoryDecodeOutcome CycleExecReady ((wbOverlapLD b overlap body).run s) := by
  let cut := indexedEodState 1208 overlap s
  have regs := indexedEodState_regs 1208 overlap s
  have flag : featureAt cut.regs .FEAT_BTI = b := by rw [regs]; exact feature
  have after := cycleExecReady_sameRegs regs phase
  have runBody (wb wbU : Bool) :=
    eodProgram_memoryOutcome b (body wb wbU) cut taken flag (fun guard => .inl (ordinary wb wbU guard))
  cases overlap
  · exact runBody true false
  · let drawType : Undef Int := .range 0 3
    have valid : drawType.Safe := by change (0 : Int) ≤ 3; decide
    obtain ⟨v, draw⟩ := undef_pure drawType valid (nextLabel 1208 s) (bumpState 1208 s)
    let selected := match Sail.Int.toNatChecked v with
      | 0 => nopProg
      | 1 => undefProg
      | 2 => body true true
      | _ => body false false
    have result : (wbOverlapLD b true body).run s = (EodCases.eodW b selected).run cut := by
      simp only [wbOverlapLD, ite_true, Prog.run_choose]
      rw [show (Undef.range 0 3) = drawType from rfl, draw]
      dsimp only [selected, cut, indexedEodState, ite_true]
      generalize Sail.Int.toNatChecked v = rank
      rcases rank with _ | _ | _ | rank <;> rfl
    rw [result]
    have selectedLive (rank : Nat) :
        MemoryDecodeOutcome CycleExecReady ((EodCases.eodW b (match rank with
          | 0 => nopProg | 1 => undefProg | 2 => body true true | _ => body false false)).run cut) := by
      rcases rank with _ | _ | _ | rank
      · exact eodProgram_memoryOutcome b nopProg cut taken flag (fun _ => .inl (.inr ⟨cut, rfl, exec_to_end after⟩))
      · exact eodProgram_memoryOutcome b undefProg cut taken flag (fun _ => .inr ⟨cut, rfl, after⟩)
      · exact runBody true true
      · exact runBody false false
    exact selectedLive (Sail.Int.toNatChecked v)

theorem storeIndexOverlap_memoryOutcome (b overlap : Bool) (body : Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = b)
    (phase : CycleExecReady s)
    (taken : let cut := indexedEodState 1209 overlap s
      featureAt cut.regs .FEAT_BTI = true → btiFault cut = true →
        ∃ t, AArch64_BranchTargetException (pcBits cut) cut = .error (.User (.Error_ExceptionTaken ())) t ∧
          CycleEpilogueReady t)
    (ordinary : ∀ rtU, let cut := indexedEodState 1209 overlap s
      b = false ∨ btiFault cut = false → MemoryBodyOutcome CycleExecReady ((body rtU).run cut)) :
    MemoryDecodeOutcome CycleExecReady ((wbOverlapST b overlap body).run s) := by
  let cut := indexedEodState 1209 overlap s
  have regs := indexedEodState_regs 1209 overlap s
  have flag : featureAt cut.regs .FEAT_BTI = b := by rw [regs]; exact feature
  have after := cycleExecReady_sameRegs regs phase
  have runBody (rtU : Bool) :=
    eodProgram_memoryOutcome b (body rtU) cut taken flag (fun guard => .inl (ordinary rtU guard))
  cases overlap
  · exact runBody false
  · let drawType : Undef Int := .range 0 3
    have valid : drawType.Safe := by change (0 : Int) ≤ 3; decide
    obtain ⟨v, draw⟩ := undef_pure drawType valid (nextLabel 1209 s) (bumpState 1209 s)
    let selected := match Sail.Int.toNatChecked v with
      | 0 => body false
      | 1 => nopProg
      | 2 => undefProg
      | _ => body true
    have result : (wbOverlapST b true body).run s = (EodCases.eodW b selected).run cut := by
      simp only [wbOverlapST, ite_true, Prog.run_choose]
      rw [show (Undef.range 0 3) = drawType from rfl, draw]
      dsimp only [selected, cut, indexedEodState, ite_true]
      generalize Sail.Int.toNatChecked v = rank
      rcases rank with _ | _ | _ | rank <;> rfl
    rw [result]
    have selectedLive (rank : Nat) :
        MemoryDecodeOutcome CycleExecReady ((EodCases.eodW b (match rank with
          | 0 => body false | 1 => nopProg | 2 => undefProg | _ => body true)).run cut) := by
      rcases rank with _ | _ | _ | rank
      · exact runBody false
      · exact eodProgram_memoryOutcome b nopProg cut taken flag (fun _ => .inl (.inr ⟨cut, rfl, exec_to_end after⟩))
      · exact eodProgram_memoryOutcome b undefProg cut taken flag (fun _ => .inr ⟨cut, rfl, after⟩)
      · exact runBody true
    exact selectedLive (Sail.Int.toNatChecked v)

end IsaWitness.Chip.GB10
end
