/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairIndexNoME
public import IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
import all IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarIndexNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairIndexNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import IsaWitness.Std.Base.Draw

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (writeX64)
open IsaWitness.Std.Mem.Store

open IsaWitness.Std.UserView.Decode
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem pairSet_memoryOutcome (dsz : Nat) (signed rtUnknown : Bool) (rt rt2 : BitVec 5)
    (first second : BitVec dsz) (rn : BitVec 5) (wb wbUnknown : Bool) (address : BitVec 64) (s : State)
    (phase : CycleExecReady s) (noSPE : Register.SPESampleInFlight.get s.regs = false) :
    MemoryBodyOutcome CycleExecReady
      ((setPair dsz signed rtUnknown rt rt2 first second (wbTail rn wb wbUnknown address)).run s) := by
  have commitPair (a b : BitVec 64) (t : State) (regs : t.regs = s.regs) :
      MemoryBodyOutcome CycleExecReady ((wbTail rn wb wbUnknown address).run
        {t with regs := writeX64 rt2 b (writeX64 rt a t.regs)}) := by
    let mid := {t with regs := writeX64 rt a t.regs}
    have midPhase := cycleExecReady_writeX64 t (cycleExecReady_sameRegs regs phase) rt a
    have ready := cycleExecReady_writeX64 mid midPhase rt2 b
    apply wbTail_memoryOutcome rn wb wbUnknown address _ ready
    change Register.SPESampleInFlight.get (writeX64 rt2 b (writeX64 rt a t.regs)) = false
    unfold writeX64
    split <;> split <;> exact regs ▸ noSPE
  cases rtUnknown
  · simp only [setPair, Bool.false_eq_true, ite_false, setX, Prog.run_setRegs]
    exact commitPair _ _ s rfl
  · simp only [setPair, ite_true, Prog.run_choose]
    have valid : (Undef.bits (Sail.Int.toNatChecked (dsz : Int))).Safe := trivial
    obtain ⟨v, draw⟩ := undef_pure _ valid (nextLabel 6 s) (bumpState 6 s)
    obtain ⟨w, draw2⟩ := undef_pure _ valid (nextLabel 6 (bumpState 6 s)) (bumpState 6 (bumpState 6 s))
    simp only [draw, draw2, setX, Prog.run_setRegs]
    exact commitPair _ _ _ ((bump_regs _ _).trans (bump_regs _ _))

private theorem pairRead_memoryOutcome (dsz : Nat) (rtUnknown : Bool) (rt rt2 : BitVec 5)
    (va address : BitVec 64) (rn : BitVec 5) (wb wbUnknown : Bool) (acc : AccessDescriptor) (s : State)
    (width : pbytes2 dsz = 8 ∨ pbytes2 dsz = 16) (phase : CycleExecReady s)
    (noSPE : Register.SPESampleInFlight.get s.regs = false)
    (read : MemoryTransferOutcome (Mem_read__2 va (pbytes2 dsz) acc true false) s CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady ((.call (fun _ => .mem (.readP va (pbytes2 dsz) acc true)) (fun full =>
      bigEndProg fun be => setPair dsz false rtUnknown rt rt2
        (halves dsz be (Sail.BitVec.castWidth full)).1
        (halves dsz be (Sail.BitVec.castWidth full)).2 (wbTail rn wb wbUnknown address)) : Prog).run s) := by
  let body (full : BitVec (pbytes2 dsz * 8)) := bigEndProg fun be =>
    setPair dsz false rtUnknown rt rt2 (halves dsz be (Sail.BitVec.castWidth full)).1
      (halves dsz be (Sail.BitVec.castWidth full)).2 (wbTail rn wb wbUnknown address)
  change MemoryBodyOutcome CycleExecReady (((Mem_read__1 va (pbytes2 dsz) acc true) >>= fun v => (body v).run) s)
  have sizeOK : ArmFull.assert (((((pbytes2 dsz == 1) || (pbytes2 dsz == 2)) ||
      (pbytes2 dsz == 4)) || (pbytes2 dsz == 8)) || (pbytes2 dsz == 16))
      "sail-inputs/03-v8_base.sail:28184.48-28184.49" s = .ok () s := by
    rcases width with h | h <;> rw [h] <;> rfl
  unfold Mem_read__1
  dsimp only
  rw [bind_assoc, bind_okS sizeOK]
  rcases read with ⟨value, final, completed, regs⟩ | ⟨final, error, ready⟩
  · have mapped : (Sail.BitVec.castWidth <$> Mem_read__2 va (pbytes2 dsz) acc true false) s =
        .ok value final := by simp only [Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
    rw [bind_okS mapped]
    simp only [body, bigEndProg, Prog.run_bump, Prog.run_skip, Prog.run_peek]
    exact pairSet_memoryOutcome _ false _ _ _ _ _ _ _ _ _ _
      (cycleExecReady_sameRegs ((frame_bigEndState final).1.trans regs) phase)
      (((frame_bigEndState final).1.trans regs) ▸ noSPE)
  · exact .inr ⟨final, by simp only [Functor.map, EStateM.map, bind, EStateM.bind, error], ready⟩

theorem pairLoadProg_memoryOutcome (dsz : Nat) (rn rt rt2 : BitVec 5) (offset : BitVec 64)
    (tag rtUnknown post wb wbUnknown : Bool) (s : State) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (width : pbytes2 dsz = 8 ∨ pbytes2 dsz = 16) (phase : CycleExecReady s)
    (check : rn.toNat = 31 → spBad (pairBaseState s).regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState (pairBaseState s)) =
        .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (memory : ∀ va before, SimdMemoryAddress rn (pairBaseState s) va before →
      Register.SPESampleInFlight.get before.regs = false ∧
        MemoryTransferOutcome (Mem_read__2 (if post then va else va + offset) (pbytes2 dsz)
          (pairLoadAccess tag s) true false) before CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady ((pairLoadProg dsz false rn rt rt2 offset post wb wbUnknown rtUnknown tag).run s) := by
  simp only [pairLoadProg, Prog.run_bump, accGPRProg_run, Bool.not_false, Bool.and_true]
  refine baseProg_memoryOutcome rn _ (pairBaseState s) check ?_
  intro va before selected
  have regs := selected.regs.trans (pairBaseState_regs s)
  have hasLse : featureAt before.regs .FEAT_LSE2 = true := regs ▸ lse
  simp only [Prog.run_test, hasLse, ite_true]
  obtain ⟨noSPE, read⟩ := memory va before selected
  have result := pairRead_memoryOutcome dsz rtUnknown rt rt2
    (if post then va else va + offset) (va + offset) rn wb wbUnknown (pairLoadAccess tag s) before width
    (cycleExecReady_sameRegs regs phase) noSPE read
  cases post <;> simpa only [pairLoadAccess, pairBaseState, loadAccess, loadDescriptorState,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] using result

private theorem storeSource_memoryOutcome (dsz : Nat) (rt : BitVec 5) (unknown : Bool)
    (k : BitVec dsz → Prog) (s : State)
    (next : ∀ value, MemoryBodyOutcome CycleExecReady ((k value).run (if unknown then bumpState 6 s else s))) :
    MemoryBodyOutcome CycleExecReady ((storeDataProg dsz rt unknown k).run s) := by
  cases unknown
  · simp only [storeDataProg, Bool.false_eq_true, ite_false, Prog.run_peek]
    exact next _
  · simp only [storeDataProg, ite_true, Prog.run_choose]
    have valid : (Undef.bits (Sail.Int.toNatChecked (dsz : Int))).Safe := trivial
    obtain ⟨v, draw⟩ := undef_pure _ valid (nextLabel 6 s) (bumpState 6 s)
    simp only [draw]
    exact next (Sail.BitVec.castWidth v)

private theorem pairWrite_memoryOutcome {n : Nat} {s : State} (va : BitVec 64) (acc : AccessDescriptor)
    (value : BitVec (n * 8)) (rn : BitVec 5) (wb : Bool) (address : BitVec 64)
    (phase : CycleExecReady s) (noSPE : Register.SPESampleInFlight.get s.regs = false)
    (write : MemoryTransferOutcome (Mem_set__2 va n acc true false value) s CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady
      ((.call (fun _ => .mem (.writeP va n acc true value)) (fun _ => wbTail rn wb false address) : Prog).run s) := by
  change MemoryBodyOutcome CycleExecReady (((Mem_set__1 va n acc true value : SailM Unit) >>=
    fun _ => (wbTail rn wb false address).run) s)
  unfold Mem_set__1
  simp only [Sail.BitVec.castWidth_eq]
  rcases write with ⟨u, final, completed, regs⟩ | ⟨final, taken, ready⟩
  · rw [bind_okS completed]
    exact wbTail_memoryOutcome rn wb false address final (cycleExecReady_sameRegs regs phase) (regs ▸ noSPE)
  · exact .inr ⟨final, by simp only [bind, EStateM.bind, taken], ready⟩

private theorem pairStoreAccess_memoryOutcome (dsz : Nat) (rn rt rt2 : BitVec 5)
    (va offset : BitVec 64) (post wb rtUnknown : Bool) (acc : AccessDescriptor) (before : State)
    (phase : CycleExecReady before) (lse : featureAt before.regs .FEAT_LSE2 = true)
    (quiet : Register.SPESampleInFlight.get (bigEndState (bumpState 4459
      (pairStoreDataState rn rt rt2 rtUnknown before))).regs = false)
    (write : ∀ value, MemoryTransferOutcome (Mem_set__2 (if post then va else va + offset) (pbytes2 dsz)
      acc true false value) (bigEndState (bumpState 4459 (pairStoreDataState rn rt rt2 rtUnknown before)))
        CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady ((storeDataProg dsz rt (rtUnknown && rt.toNat == rn.toNat) fun d1 =>
      storeDataProg dsz rt2 (rtUnknown && rt2.toNat == rn.toNat) fun d2 =>
      .test (fun t => featureAt t.regs .FEAT_LSE2)
        (.bump 4459 <| bigEndProg fun be =>
          .call (fun _ => .mem (.writeP (if !post then va + offset else va) (pbytes2 dsz) acc true
            (Sail.BitVec.castWidth (pairFull dsz be d1 d2)))) fun _ => wbTail rn wb false (va + offset))
        (.call (fun _ => .mem (.write (BitVec.addInt (if !post then va + offset else va) 0) (pbytes dsz) acc
            (Sail.BitVec.castWidth d1))) fun _ =>
          .call (fun _ => .mem (.write (BitVec.addInt (if !post then va + offset else va) (pbytes dsz))
            (pbytes dsz) acc (Sail.BitVec.castWidth d2))) fun _ => wbTail rn wb false (va + offset))).run before) := by
  apply storeSource_memoryOutcome
  intro d1
  apply storeSource_memoryOutcome
  intro d2
  let payload := pairStoreDataState rn rt rt2 rtUnknown before
  have current : payload.regs = before.regs := pairStoreDataState_regs _ _ _ _ _
  have yes : featureAt payload.regs .FEAT_LSE2 = true := current ▸ lse
  simp only [Prog.run_test]
  change MemoryBodyOutcome CycleExecReady (if featureAt payload.regs .FEAT_LSE2 = true then _ else _)
  rw [ite_eq_left yes]
  simp only [Prog.run_bump, bigEndProg, Prog.run_skip, Prog.run_peek]
  have regs : (bigEndState (bumpState 4459 payload)).regs = before.regs :=
    (frame_bigEndState _).1.trans ((bump_regs _ _).trans current)
  have addr : (if !post then va + offset else va) = (if post then va else va + offset) := by cases post <;> rfl
  rw [addr]
  exact pairWrite_memoryOutcome _ acc _ rn wb _ (cycleExecReady_sameRegs regs phase) quiet (write _)

theorem pairStoreProg_memoryOutcome (dsz : Nat) (rn rt rt2 : BitVec 5) (offset : BitVec 64)
    (tag rtUnknown post wb : Bool) (s : State) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (phase : CycleExecReady s)
    (check : rn.toNat = 31 → spBad (pairBaseState s).regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState (pairBaseState s)) =
        .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (memory : ∀ va before, SimdMemoryAddress rn (pairBaseState s) va before →
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState rn rt rt2 rtUnknown before))
      Register.SPESampleInFlight.get atWrite.regs = false ∧
        ∀ value, MemoryTransferOutcome (Mem_set__2 (if post then va else va + offset) (pbytes2 dsz)
          (pairStoreAccess tag s) true false value) atWrite CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady ((pairStoreProg dsz rn rt rt2 offset post wb false rtUnknown tag).run s) := by
  simp only [pairStoreProg, Prog.run_bump, accGPRProg_run]
  refine baseProg_memoryOutcome rn _ (pairBaseState s) check ?_
  intro va before selected
  obtain ⟨quiet, write⟩ := memory va before selected
  have ready := cycleExecReady_sameRegs (selected.regs.trans (pairBaseState_regs s)) phase
  have lseAt : featureAt before.regs .FEAT_LSE2 = true :=
    (selected.regs.trans (pairBaseState_regs s)) ▸ lse
  exact pairStoreAccess_memoryOutcome dsz rn rt rt2 va offset post wb rtUnknown
    (pairStoreAccess tag s) before ready lseAt quiet write

private theorem signedPairRead_memoryOutcome (rn rt rt2 : BitVec 5) (va : BitVec 64)
    (rtUnknown : Bool) (acc : AccessDescriptor) (s : State) (phase : CycleExecReady s)
    (quiet : Register.SPESampleInFlight.get s.regs = false)
    (first : MemoryTransferOutcome (Mem_read (BitVec.addInt va 0) 4 acc) s CycleEpilogueReady)
    (second : ∀ v t, Mem_read (BitVec.addInt va 0) 4 acc s = .ok v t →
      MemoryTransferOutcome (Mem_read (BitVec.addInt va 4) 4 acc) t CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady
      ((.call (fun _ => .mem (.read (BitVec.addInt va 0) 4 acc)) (fun left =>
        .call (fun _ => .mem (.read (BitVec.addInt va 4) 4 acc)) (fun right =>
          setPair 32 true rtUnknown rt rt2 left right (wbTail rn false false va))) : Prog).run s) := by
  simp only [Prog.run_call, IsaWitness.Std.Call.run, Mem.Call.run]
  rcases first with ⟨left, t, leftOk, leftRegs⟩ | ⟨t, fault, ready⟩
  · simp only [leftOk]
    rcases second left t leftOk with ⟨right, u, rightOk, rightRegs⟩ | ⟨u, fault, ready⟩
    · simp only [rightOk]
      have same := rightRegs.trans leftRegs
      exact pairSet_memoryOutcome 32 true rtUnknown rt rt2 left right rn false false va u
        (cycleExecReady_sameRegs same phase) (same ▸ quiet)
    · exact .inr ⟨u, by simp only [fault], ready⟩
  · exact .inr ⟨t, by simp only [fault], ready⟩

theorem signedPairLoadProg_memoryOutcome (rn rt rt2 : BitVec 5) (offset : BitVec 64)
    (rtUnknown tag : Bool) (s : State) (phase : CycleExecReady s)
    (check : rn.toNat = 31 → spBad (pairBaseState s).regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState (pairBaseState s)) =
        .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (memory : ∀ va before, SimdMemoryAddress rn (pairBaseState s) va before →
      Register.SPESampleInFlight.get before.regs = false ∧
      MemoryTransferOutcome (Mem_read (BitVec.addInt (va + offset) 0) 4 (pairLoadAccess tag s))
        before CycleEpilogueReady ∧
      ∀ v t, Mem_read (BitVec.addInt (va + offset) 0) 4 (pairLoadAccess tag s) before = .ok v t →
        MemoryTransferOutcome (Mem_read (BitVec.addInt (va + offset) 4) 4 (pairLoadAccess tag s))
          t CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady ((pairLoadProg 32 true rn rt rt2 offset false false false rtUnknown tag).run s) := by
  simp only [pairLoadProg, Prog.run_bump, accGPRProg_run, Bool.not_true, Bool.and_false, Bool.not_false,
    ite_true, pbytes, Sail.BitVec.castWidth_eq]
  refine baseProg_memoryOutcome rn _ (pairBaseState s) check ?_
  intro va before selected
  have regs := selected.regs.trans (pairBaseState_regs s)
  obtain ⟨quiet, first, second⟩ := memory va before selected
  simp only [Prog.run_test, Bool.false_eq_true, ite_false]
  exact signedPairRead_memoryOutcome rn rt rt2 (va + offset) rtUnknown (pairLoadAccess tag s) before
    (cycleExecReady_sameRegs regs phase) quiet first second

private theorem choiceRange_memoryOutcome (site : Nat) (upper : Int) (valid : 0 ≤ upper) (s : State)
    (body : Int → Prog)
    (checked : ∀ value, MemoryDecodeOutcome CycleExecReady ((body value).run (bumpState site s))) :
    MemoryDecodeOutcome CycleExecReady ((Prog.choose site (.range 0 upper) body).run s) := by
  let choice : Undef Int := .range 0 upper
  have safe : choice.Safe := valid
  obtain ⟨value, draw⟩ := undef_pure choice safe (nextLabel site s) (bumpState site s)
  have actual : (Prog.choose site (.range 0 upper) body).run s = (body value).run (bumpState site s) := by
    rw [Prog.run_choose, show (Undef.range 0 upper) = choice from rfl, draw]
  rw [actual]
  exact checked value

private theorem pairIndexNop_memoryOutcome (b : Bool) (s : State) (feature : featureAt s.regs .FEAT_BTI = b)
    (phase : CycleExecReady s) (bti : ∃ t, AArch64_BranchTargetException (pcBits s) s =
      .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t) :
    MemoryDecodeOutcome CycleExecReady ((EodCases.eodW b nopProg).run s) :=
  eodProgram_memoryOutcome b nopProg s (fun _ _ => bti) feature (fun _ => .inl (.inr ⟨s, rfl, exec_to_end phase⟩))

private theorem pairIndexUndef_memoryOutcome (b : Bool) (s : State) (feature : featureAt s.regs .FEAT_BTI = b)
    (phase : CycleExecReady s) (bti : ∃ t, AArch64_BranchTargetException (pcBits s) s =
      .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t) :
    MemoryDecodeOutcome CycleExecReady ((EodCases.eodW b undefProg).run s) :=
  eodProgram_memoryOutcome b undefProg s (fun _ _ => bti) feature (fun _ => .inr ⟨s, rfl, phase⟩)

theorem ldpOverlap_memoryOutcome (b overlap : Bool) (body : Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = b)
    (phase : CycleExecReady s)
    (bti : let cut := indexedEodState 1197 overlap s
      ∃ t, AArch64_BranchTargetException (pcBits cut) cut =
        .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (execute : ∀ rtU, let cut := indexedEodState 1197 overlap s
      b = false ∨ btiFault cut = false → MemoryBodyOutcome CycleExecReady ((body rtU).run cut)) :
    MemoryDecodeOutcome CycleExecReady ((ldpOverlap b overlap body).run s) := by
  let cut := indexedEodState 1197 overlap s
  have flag : featureAt cut.regs .FEAT_BTI = b := by rw [indexedEodState_regs]; exact feature
  have cutPhase := cycleExecReady_sameRegs (indexedEodState_regs 1197 overlap s) phase
  cases overlap
  · exact eodProgram_memoryOutcome b _ s (fun _ _ => bti) feature (fun guard => .inl (execute false guard))
  · simp only [ldpOverlap, ite_true]
    apply choiceRange_memoryOutcome _ _ (by decide)
    intro value
    generalize Sail.Int.toNatChecked value = rank
    rcases rank with _ | _ | rank
    · exact pairIndexNop_memoryOutcome b cut flag cutPhase bti
    · exact pairIndexUndef_memoryOutcome b cut flag cutPhase bti
    · exact eodProgram_memoryOutcome b _ cut (fun _ _ => bti) flag (fun guard => .inl (execute true guard))

theorem pairIndexOverlap_memoryOutcome (b overlapWB overlapPair : Bool) (body : Bool → Bool → Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = b)
    (phase : CycleExecReady s)
    (earlyBti : let cut := indexedEodState 1208 overlapWB s
      ∃ t, AArch64_BranchTargetException (pcBits cut) cut = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (bodyBti : let cut := indexedEodState 1197 overlapPair (indexedEodState 1208 overlapWB s)
      ∃ t, AArch64_BranchTargetException (pcBits cut) cut = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (execute : ∀ rtU wbU wb, let cut := indexedEodState 1197 overlapPair (indexedEodState 1208 overlapWB s)
      b = false ∨ btiFault cut = false → MemoryBodyOutcome CycleExecReady ((body rtU wbU wb).run cut)) :
    MemoryDecodeOutcome CycleExecReady ((pairOverlapLD b overlapWB overlapPair true body).run s) := by
  let wbCut := indexedEodState 1208 overlapWB s
  have flag : featureAt wbCut.regs .FEAT_BTI = b := by rw [indexedEodState_regs]; exact feature
  have wbPhase := cycleExecReady_sameRegs (indexedEodState_regs 1208 overlapWB s) phase
  have bodyPath (wbU wb : Bool) :=
    ldpOverlap_memoryOutcome b overlapPair (fun rtU => body rtU wbU wb) wbCut flag wbPhase bodyBti (fun rtU => execute rtU wbU wb)
  cases overlapWB
  · exact bodyPath false true
  · simp only [pairOverlapLD, ite_true]
    apply choiceRange_memoryOutcome _ _ (by decide)
    intro value
    generalize Sail.Int.toNatChecked value = rank
    rcases rank with _ | _ | _ | rank
    · exact pairIndexNop_memoryOutcome b wbCut flag wbPhase earlyBti
    · exact pairIndexUndef_memoryOutcome b wbCut flag wbPhase earlyBti
    · exact bodyPath true true
    · exact bodyPath false false



end IsaWitness.Chip.GB10
end
