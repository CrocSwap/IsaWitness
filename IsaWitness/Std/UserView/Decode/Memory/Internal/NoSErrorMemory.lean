/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError

import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StrNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.UserView IsaWitness.Std.MemStep

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

private abbrev ReturnsOrTakes {α : Type} (result : EStateM.Result (Sail.Error exception) State α) : Prop :=
  (∃ value final, result = .ok value final) ∨
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final

private theorem returnsOrTakes_bind {α β : Type} {action : SailM α} {s : State} {tail : α → SailM β}
    (first : ReturnsOrTakes (action s))
    (next : ∀ value state, action s = .ok value state → ReturnsOrTakes (tail value state)) :
    ReturnsOrTakes ((action >>= tail) s) := by
  rcases first with ⟨value, state, normal⟩ | ⟨state, taken⟩
  · simpa only [bind, EStateM.bind, normal] using next value state normal
  · exact Or.inr ⟨state, by simp only [bind, EStateM.bind, taken]⟩

private theorem noSError_noSee {α : Type} {action : SailM α} {s : State}
    (outcome : ReturnsOrTakes (action s)) : AvoidsSErrorAt action s ∧ NoSee (action s) := by
  rcases outcome with ⟨value, t, normal⟩ | ⟨t, taken⟩
  · exact ⟨avoidsSErrorOfOk normal, by rw [normal]; trivial⟩
  · refine ⟨?_, by rw [taken]; rfl⟩
    intro b u failed
    rw [taken] at failed
    cases failed

private theorem speTail_returns (s : State) : ∃ final, speTail.run s = .ok () final := by
  rw [speTail, Prog.run_test]
  split <;> exact ⟨_, rfl⟩

private theorem loadSuffix_returnsOrTakes {n : Nat} (action : SailM (BitVec n)) (s : State)
    (Rt : BitVec 5) (value : BitVec n → BitVec 64) (safe : ReturnsOrTakes (action s)) :
    ReturnsOrTakes ((action >>= fun data => (setX Rt (value data) speTail).run) s) := by
  apply returnsOrTakes_bind safe
  intro data state _
  simp only [setX, Prog.run_setRegs]
  obtain ⟨final, result⟩ := speTail_returns { state with regs := Forms.AddSubShift.writeX64 Rt (value data) state.regs }
  exact Or.inl ⟨(), final, result⟩

private theorem baseProg_returnsOrTakes (Rn : BitVec 5) (k : BitVec 64 → Prog) (s : State)
    (check : Rn.toNat = 31 → spBad s.regs = true →
      ∃ u, AArch64_SPAlignmentFault () (spCheckState s) =
        .error (.User (.Error_ExceptionTaken ())) u)
    (stack : Rn.toNat = 31 → spBad s.regs = false →
      ReturnsOrTakes ((k (spCheckState s).regs.SP_EL0).run (spCheckState s)))
    (general : Rn.toNat ≠ 31 → ReturnsOrTakes ((k (rd64 Rn s.regs)).run s)) :
    ReturnsOrTakes ((baseProg Rn k).run s) := by
  unfold baseProg
  by_cases useSP : Rn.toNat = 31
  · simp only [useSP, ite_true]
    have cut : skipState (regime0Sites (bumpState 1352 s).regs ++ [667]) (bumpState 1352 s) =
        spCheckState s := by rw [LdstKit.skipState_append]; rfl
    have regs : (spCheckState s).regs = s.regs := by
      simp [spCheckState, skipState_regs, bump_regs]
    simp only [spCheckProg, Prog.run_bump, Prog.run_skip, cut, Prog.run_test]
    cases bad : spBad s.regs with
    | false =>
      simpa only [regs, bad, Bool.false_eq_true, ite_false, Prog.run_peek] using stack useSP bad
    | true =>
      obtain ⟨u, taken⟩ := check useSP bad
      simp only [regs, bad, ite_true, Prog.run_call, Call.run, Exc.run]
      exact Or.inr ⟨u, by rw [taken]⟩
  · simpa only [ite_eq_right useSP, Prog.run_peek] using general useSP

private theorem loadNoWritebackProg_returnsOrTakes (first second : Nat) (tag : Bool) (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5)
    (offset : BitVec 64) (s : State)
    (spFault : Rn.toNat = 31 → spBad (loadBaseState first second s).regs = true →
      ∃ u, AArch64_SPAlignmentFault () (spCheckState (loadBaseState first second s)) =
        .error (.User (.Error_ExceptionTaken ())) u)
    (stackRead : Rn.toNat = 31 → spBad (loadBaseState first second s).regs = false →
      let atRead := spCheckState (loadBaseState first second s)
      ReturnsOrTakes ((Mem.Call.read (atRead.regs.SP_EL0 + offset) (dbytes dsz) (loadAccess first second tag s)).run atRead))
    (gprRead : Rn.toNat ≠ 31 →
      let atRead := loadBaseState first second s
      ReturnsOrTakes ((Mem.Call.read (rd64 Rn atRead.regs + offset) (dbytes dsz) (loadAccess first second tag s)).run atRead)) :
    ReturnsOrTakes ((loadProg first second dsz regsize signed Rn Rt offset false false false tag).run s) := by
  simp only [loadProg, Prog.run_bump, accGPRProg_run, wbTail, Bool.false_eq_true, ite_false]
  refine baseProg_returnsOrTakes Rn _ (loadBaseState first second s) spFault ?_ ?_
  · intro isSP goodSP
    let atRead := spCheckState (loadBaseState first second s)
    change ReturnsOrTakes (((Mem.Call.read (atRead.regs.SP_EL0 + offset) (dbytes dsz) (loadAccess first second tag s)).run >>=
      fun data => (setX Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth data)) speTail).run) atRead)
    exact loadSuffix_returnsOrTakes _ _ Rt _ (stackRead isSP goodSP)
  · intro isGPR
    let atRead := loadBaseState first second s
    change ReturnsOrTakes (((Mem.Call.read (rd64 Rn atRead.regs + offset) (dbytes dsz) (loadAccess first second tag s)).run >>=
      fun data => (setX Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth data)) speTail).run) atRead)
    exact loadSuffix_returnsOrTakes _ _ Rt _ (gprRead isGPR)

private theorem writeAndSample_returnsOrTakes {n : Nat} {s : State} (va : BitVec 64)
    (acc : AccessDescriptor) (value : BitVec (n * 8))
    (write : (∃ u, Mem_set__2 va n acc false false value s = .ok () u) ∨
      ∃ u, Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ())) u) :
    ReturnsOrTakes ((.call (fun _ => .mem (.write va n acc value)) (fun _ => speTail) : Prog).run s) := by
  change ReturnsOrTakes (((Mem_set va n acc value : SailM Unit) >>= fun _ => speTail.run) s)
  unfold Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  have result : ReturnsOrTakes (Mem_set__2 va n acc false false value s) := by
    rcases write with ⟨t, normal⟩ | ⟨t, taken⟩
    · exact Or.inl ⟨(), t, normal⟩
    · exact Or.inr ⟨t, taken⟩
  refine returnsOrTakes_bind result ?_
  intro _ next _
  obtain ⟨final, result⟩ := speTail_returns next
  exact Or.inl ⟨(), final, result⟩

/-- The exact non-writeback memory decoder excludes SError on both its
ordinary access and the architectural exception paths. -/
theorem loadNoWriteback_decode_noSError {real : Type} [SailReal real] {form : Form} {s : State}
    {sites : List Nat} {word : BitVec 32} {body : SailM Unit}
    (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (first second : Nat) (tag : Bool) (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body) (loadDecodeState form sites s))
    (execution : body (loadDecodeState form sites s) =
      (loadProg first second dsz regsize signed Rn Rt offset false false false tag).run (loadDecodeState form sites s))
    (stackEntry : LoadStackEntry Rn (loadBaseState first second (loadDecodeState form sites s)))
    (memoryReady : let decoded := loadDecodeState form sites s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady Rn (dbytes dsz) offset (loadBaseState first second decoded) (loadAccess first second tag decoded))
    : AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 word) s := by
  refine noSError_a64_bti_at (encode := fun _ => word) (body := fun _ => body)
    () s ready off nonReset dispatch ?_
  dsimp only
  intro ordinary
  let decoded := loadDecodeState form sites s
  have spFault : LoadStackEntry Rn (loadBaseState first second decoded) := stackEntry
  have leaf := memoryReady ordinary
  unfold LoadReadReady at leaf
  have memoryRun (spOK : Rn.toNat = 31 → spBad (loadBaseState first second decoded).regs = false) :
      let atBase := loadBaseState first second decoded
      let atRead := if Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 Rn atRead.regs
      let action := (Mem.Call.read (base + offset) (dbytes dsz) (loadAccess first second tag decoded)).run
      (∃ data u, action atRead = .ok data u) ∨
        ∃ u, action atRead = .error (.User (.Error_ExceptionTaken ())) u := by
    obtain ⟨_, readReady⟩ := leaf spOK
    exact readReady.normalOrFault_ofWidth rfl ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl width
  refine noSError_noSee (s := decoded) (action := body) ?_
  rw [execution]
  refine loadNoWritebackProg_returnsOrTakes first second tag dsz regsize signed Rn Rt offset decoded spFault ?_ ?_
  · intro useSP goodSP
    simpa only [useSP, ite_true] using memoryRun (fun _ => goodSP)
  · intro useGPR
    simpa only [ite_eq_right useGPR] using memoryRun (fun impossible => False.elim (useGPR impossible))

/-- The exact non-writeback memory decoder excludes SError on both its
ordinary access and the architectural exception paths. -/
theorem storeNoWriteback_decode_noSError {real : Type} [SailReal real] {form : Form} {s : State}
    {sites : List Nat} {word : BitVec 32} {body : SailM Unit}
    (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (first second : Nat) (tag : Bool) (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body) (loadDecodeState form sites s))
    (execution : body (loadDecodeState form sites s) =
      (storeProg first second dsz Rn Rt offset false false false false tag).run (loadDecodeState form sites s))
    (stack : LoadStackEntry Rn (loadBaseState first second (loadDecodeState form sites s)))
    (memory : let decoded := loadDecodeState form sites s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady Rn Rt dsz offset (loadBaseState first second decoded) (storeAccess first second tag decoded))
    : AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 word) s := by
  refine noSError_a64_bti_at (encode := fun _ => word) (body := fun _ => body)
    () s ready off nonReset dispatch ?_
  dsimp only
  intro ordinary
  let decoded := loadDecodeState form sites s
  have leaf := memory ordinary
  unfold StoreWriteReady at leaf
  refine noSError_noSee (s := decoded) (action := body) ?_
  rw [execution]
  simp only [storeProg, Prog.run_bump, accGPRProg_run, storeDataProg, wbTail, Bool.false_eq_true, ite_false]
  refine baseProg_returnsOrTakes Rn _ (loadBaseState first second decoded) stack ?_ ?_
  · intro isSP goodSP
    simp only [Prog.run_peek]
    apply writeAndSample_returnsOrTakes
    simpa only [isSP, ite_true, storeAccess, loadDescriptorState, decoded] using leaf (fun _ => goodSP)
  · intro isGpr
    simp only [Prog.run_peek]
    apply writeAndSample_returnsOrTakes
    simpa only [ite_eq_right isGpr, storeAccess, loadDescriptorState, decoded] using leaf (fun impossible => False.elim (isGpr impossible))

theorem loadU_decode_noSError {real : Type} [SailReal real] {form : Form} {s : State}
    {sites : List Nat} {word : BitVec 32} {body : SailM Unit}
    (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body) (loadDecodeState form sites s))
    (execution : body (loadDecodeState form sites s) =
      (loadUProg dsz regsize signed Rn Rt offset).run (loadDecodeState form sites s))
    (stackEntry : LoadUStackEntry Rn (loadDecodeState form sites s))
    (memoryReady : let decoded := loadDecodeState form sites s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadUReadReady Rn (dbytes dsz) offset decoded)
    :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 word) s :=
  loadNoWriteback_decode_noSError ready off nonReset 4463 4464 (Rn.toNat != 31) dsz regsize signed
    Rn Rt offset width dispatch
    (by simpa only [loadUProg, loadProg, wbTail, Bool.false_eq_true, ite_false] using execution)
    stackEntry memoryReady

open Forms.LoadStore.LdrImmU in
/-- The actual unsigned-immediate LDR body uses the checked data-read path.
Architectural stack and BTI exceptions use their respective entry handoffs. -/
theorem ldrImmU_noSError {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (stackEntry : LoadUStackEntry x.Rn (ldrDecodeState s))
    (memory : let decoded := ldrDecodeState s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
      ∃ c, PlainGprReadReady atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded) c)
:
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have width : dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    split <;> decide
  exact loadU_decode_noSError (sites := [4471, 4472, 4473]) ready off nonReset (dsz x) (regsz x) false x.Rn x.Rt (offset x)
    (.inr width) (decode_eq real x _ s (BtiStep.ready_see form s ready))
    (exec_eq x _ (memReady_decode form.seeIndex [4471, 4472, 4473] (memReady_of ready)))
    stackEntry memory

open Forms.LoadStore.LdrhImmU in
theorem ldrhImmU_noSError {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (stack : LoadUStackEntry x.Rn (loadDecodeState form [4489, 4490, 4491] s))
    (memory : let decoded := loadDecodeState form [4489, 4490, 4491] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadUReadReady x.Rn (dbytes (dsz x)) (offset x) decoded)
:
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  loadU_decode_noSError (sites := [4489, 4490, 4491]) ready off nonReset (dsz x) (regsz x) false x.Rn x.Rt (offset x)
    (.inr (.inl (by unfold dbytes dsz; decide +kernel))) (decode_eq real x _ s (BtiStep.ready_see form s ready))
    (exec_eq x _ (memReady_decode form.seeIndex [4489, 4490, 4491] (memReady_of ready)))
    stack memory

open Forms.LoadStore.Ldur in
theorem ldur_noSError {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (stack : LoadStackEntry x.Rn (loadBaseState 4614 4615 (loadDecodeState form [4616, 4617, 4618] s)))
    (memory : let decoded := loadDecodeState form [4616, 4617, 4618] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4614 4615 decoded)
          (loadAccess 4614 4615 (tc x) decoded))
:
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4616, 4617, 4618] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false (tc x)
  let b := featureAt s.regs .FEAT_BTI
  have config : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = b := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq b real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind b code.run code after feature config.nRW config.aa64el0 rfl).symm
  have width : dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    split <;> decide
  exact loadNoWriteback_decode_noSError (sites := [4616, 4617, 4618]) ready off nonReset
    4614 4615 (tc x) (dsz x) (regsz x) false x.Rn x.Rt (offset x) (.inr width) dispatch rfl stack memory

open Forms.LoadStore.StrImmU in
theorem strImmU_noSError {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (stack : LoadStackEntry x.Rn (loadBaseState 4463 4464 (loadDecodeState form [4525, 4526, 4527] s)))
    (memory : let decoded := loadDecodeState form [4525, 4526, 4527] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4463 4464 decoded)
          (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded))
:
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine storeNoWriteback_decode_noSError (sites := [4525, 4526, 4527]) ready off nonReset
    4463 4464 (x.Rn.toNat != 31) (dsz x) x.Rn x.Rt (offset x)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory
  have executed := exec_eq x _ (memReady_decode form.seeIndex [4525, 4526, 4527] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, storeUProg, storeProg, storeDataProg, wbTail, Bool.false_eq_true, ite_false] using executed

open Forms.LoadStore.Stur in
theorem stur_noSError {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (nonReset : BttNotReset s.regs)
    (stack : LoadStackEntry x.Rn (loadBaseState 4614 4615 (loadDecodeState form [4637, 4638, 4639] s)))
    (memory : let decoded := loadDecodeState form [4637, 4638, 4639] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4614 4615 decoded)
          (storeAccess 4614 4615 (tc x) decoded))
:
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4637, 4638, 4639] s
  let code := storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x)
  let b := featureAt s.regs .FEAT_BTI
  have cfg : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = b := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq b real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapST,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind b code.run code after feature cfg.nRW cfg.aa64el0 rfl).symm
  exact storeNoWriteback_decode_noSError (sites := [4637, 4638, 4639]) ready off nonReset 4614 4615 (tc x)
    (dsz x) x.Rn x.Rt (offset x) dispatch rfl stack memory

end IsaWitness.Std.UserView.Decode
end
