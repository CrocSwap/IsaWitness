/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Frame.Internal.BttKeep
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleStmt
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBttAssembly
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! # Cycle-wide Branchtypetaken preservation (L1 item 3)

The `BttKeep` generator closes every callee of the cycle outside per-form decode-execute: the draws
    and `Halted`,
`TakePendingInterrupts` (with the six interrupt entries and `AArch64_TakeException`),
    `CheckResetCatch`, the debug
catches, `__FetchInstr` (with its fault path), the PMU/SPE frames, the instruction handlers
    (`AArch64_UndefinedFault`,
the A32/T32 unallocated entries) and the cycle end (`SSAdvance`, `AArch32_ITAdvance`,
    ...). `bttPreserved_at`
assembles one `__TopLevel` step from them, the cycle invariant `CycleInv` of `cycle_noModelError`
    (L1 item 8) and one
named hypothesis, `hDec`: `__DecodeExecute` keeps `Branchtypetaken ≠ RESET` from the invariant (EL0)
    states where it
runs (per-form decode-execute, L1 item 1). The invariant matters: at EL1+ an `RMR_ELx` write with RR
    set reaches
`TakeReset` (BttPreserved's O2), so decode-execute does not keep it from every state. -/
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS
namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000
#btt_gen ArmFull.Functions.Halted
#btt_gen ArmFull.Functions.undefined_InterruptReq
#btt_gen ArmFull.Functions.TakePendingInterrupts
#btt_gen ArmFull.Functions.CheckResetCatch
#btt_gen ArmFull.Functions.UsingAArch32
#btt_gen ArmFull.Functions.AArch32_TakePhysicalSErrorException
#btt_gen ArmFull.Functions.AArch64_TakePhysicalSErrorException
#btt_gen ArmFull.Functions.undefined___InstrEnc
#btt_gen ArmFull.Functions.EDSCR_read
#btt_gen ArmFull.Functions.EDSCR_write
#btt_gen ArmFull.Functions.CheckPendingOSUnlockCatch
#btt_gen ArmFull.Functions.CheckPendingResetCatch
#btt_gen ArmFull.Functions.CheckPendingExceptionCatch
#btt_gen ArmFull.Functions.ThisInstrAddr
#btt_gen ArmFull.Functions.__FetchInstr
#btt_gen ArmFull.Functions.__CheckForEmulatorTermination
#btt_gen ArmFull.Functions.PMUEvent
#btt_gen ArmFull.Functions.__DefaultCond
#btt_gen ArmFull.Functions.__SetThisInstrDetails
#btt_gen ArmFull.Functions.SPEPreExecution
#btt_gen ArmFull.Functions.UnallocatedA32_Instruction
#btt_gen ArmFull.Functions.UnallocatedT32_16_Instruction
#btt_gen ArmFull.Functions.UnallocatedT32_32_Instruction
#btt_gen ArmFull.Functions.Unreachable
#btt_gen ArmFull.Functions.AArch64_UndefinedFault
#btt_gen ArmFull.Functions.SPEPostExecution
#btt_gen ArmFull.Functions.AArch64_ExecutingERETInstr
#btt_gen ArmFull.Functions.ThisInstrLength
#btt_gen ArmFull.Functions.AArch32_ITAdvance
#btt_gen ArmFull.Functions.SSAdvance

/-! ## The cycle frames keep `Branchtypetaken ≠ RESET` (all states) -/

theorem cycleDrawsK : BttKeep (cycleDraws : SailM InterruptReq) := by
  unfold cycleDraws
  repeat' (first
    | cs_heads IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; btt_write)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg; btt_write)
    | btt_param
    | ev_known IsaWitness.Std.UserView.Btt.BttAuto
    | cs_prims IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem topHandlerK (e : exception) : BttKeep (topHandler e : SailM Unit) := by
  unfold topHandler
  repeat' (first
    | cs_heads IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; btt_write)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg; btt_write)
    | btt_param
    | ev_known IsaWitness.Std.UserView.Btt.BttAuto
    | cs_prims IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem userPrefixK : BttKeep (userPrefix : SailM (__InstrEnc × BitVec 32)) := by
  unfold userPrefix
  repeat' (first
    | cs_heads IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; btt_write)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg; btt_write)
    | btt_param
    | ev_known IsaWitness.Std.UserView.Btt.BttAuto
    | cs_prims IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem userFetchAddrK : BttKeep (userFetchAddr : SailM (BitVec 64)) := by
  unfold userFetchAddr
  repeat' (first
    | cs_heads IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; btt_write)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg; btt_write)
    | btt_param
    | ev_known IsaWitness.Std.UserView.Btt.BttAuto
    | cs_prims IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem userMidK (enc : __InstrEnc) (w : BitVec 32) : BttKeep (userMid enc w : SailM Unit) := by
  unfold userMid
  repeat' (first
    | cs_heads IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; btt_write)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg; btt_write)
    | btt_param
    | ev_known IsaWitness.Std.UserView.Btt.BttAuto
    | cs_prims IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem execHandlerK (enc : __InstrEnc) (w : BitVec 32) (ex : exception) : BttKeep
    (execHandler enc w ex : SailM Unit) :=
  by
  unfold execHandler
  repeat' (first
    | cs_heads IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; btt_write)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg; btt_write)
    | btt_param
    | ev_known IsaWitness.Std.UserView.Btt.BttAuto
    | cs_prims IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem userEndK : BttKeep (userEnd : SailM Unit) := by
  unfold userEnd
  repeat' (first
    | cs_heads IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; btt_write)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg; btt_write)
    | btt_param
    | ev_known IsaWitness.Std.UserView.Btt.BttAuto
    | cs_prims IsaWitness.Std.UserView.Btt.bttClosed
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem tpiK (req : InterruptReq) : BttKeep (TakePendingInterrupts req : SailM Bool) :=
  BttAuto.ArmFull.Functions.TakePendingInterrupts req
theorem fetchK (pc : BitVec 64) : BttKeep (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) :=
  BttAuto.ArmFull.Functions.__FetchInstr pc
theorem pmuK (ev : BitVec 16) : BttKeep (PMUEvent ev : SailM Unit) :=
  BttAuto.ArmFull.Functions.PMUEvent ev

theorem toKeeps {α : Type} {p : SailM α} (h : BttKeep p) (t : State) : KeepsBtt p t := by
  intro hb
  have := (bttKeep_iff p).1 h t hb
  revert this
  unfold BttNotReset
  rcases p t with ⟨_, u⟩ | ⟨_, u⟩ <;> exact id

theorem keeps_bindI {α β : Type} {x : SailM α} {f : α → SailM β} {s : State} (hx : KeepsBtt x s)
    (hf : ∀ v t, x s = .ok v t → KeepsBtt (f v) t) : KeepsBtt (x >>= f) s := by
  intro hb
  have h1 := hx hb
  show BttNotReset (Kit.Core.ObservationFrame.stateOf (EStateM.bind x f s)).regs
  unfold EStateM.bind
  revert h1
  rcases hr : x s with ⟨v, t⟩ | ⟨e, t⟩
  · intro h1; exact hf v t hr h1
  · intro h1; exact h1

theorem keeps_tryCatchI {α : Type} {x : SailM α} {h : exception → SailM α} {s : State}
    (hx : KeepsBtt x s)
    (hh : ∀ e t, KeepsBtt (h e) t) : KeepsBtt (sailTryCatch x h) s :=
  keeps_tryCatch hx fun e t _ => hh e t

section
variable {real : Type} [SailReal real]

theorem userBody_bttAt_a64 {P I E : State → Prop} (hR : CycleInv P I E)
    (hDec : ∀ w t, I t → KeepsBtt (__DecodeExecute (real := real) .__A64 w : SailM Unit) t)
        (t : State) (it : P t) :
    KeepsBtt (userBody (real := real)) t := by
  obtain ⟨-, -, -, -, -, -, -, prefixK, fetchAddrK, fetchScope, fetchK', midK', -, -, -, -, -, -⟩ :=
    (cycleInv_iff P I E).1 hR
  unfold userBody
  refine keeps_bindI (toKeeps userPrefixK t) fun d t3 h3 => ?_
  have i3 : P t3 := pres_ok prefixK it h3
  refine keeps_bindI (keeps_tryCatchI ?_ fun ex t' => toKeeps (execHandlerK _ _ ex) t') fun _ t4 _
      =>
    toKeeps userEndK t4
  refine keeps_bindI (toKeeps userFetchAddrK t3) fun pc t5 h5 => ?_
  have i5 : P t5 := pres_ok fetchAddrK i3 h5
  refine keeps_bindI (toKeeps (fetchK pc) t5) fun f t6 h6 => ?_
  obtain ⟨enc, opcode⟩ := f
  have a64 := scoped_fetch_encoding (fetchScope t3 pc t5 i3 h5) h6
  subst enc
  have i6 : I t6 := by simpa only [h6, cycleOutcomeReady_ok_iff] using fetchK' pc t5 i5
  refine keeps_bindI (toKeeps (userMidK _ _) t6) fun _ t7 h7 => ?_
  have i7 : I t7 := pres_ok (midK' _ _) i6 h7
  exact keeps_bindI (hDec opcode t7 i7) fun _ t8 _ => toKeeps (pmuK _) t8

theorem userBody_bttAt {P I E : State → Prop} (hR : CycleInv P I E)
    (hDec : ∀ enc w t, I t → KeepsBtt (__DecodeExecute (real := real) enc w : SailM Unit) t)
        (t : State) (it : P t) :
    KeepsBtt (userBody (real := real)) t :=
  userBody_bttAt_a64 hR (hDec .__A64) t it

/-- **Cycle-wide Branchtypetaken preservation.** From a state of the cycle invariant `I` (L1 item 8,
    as in
`cycle_noModelError`), one `__TopLevel` step ends (normally or
    not) with `Branchtypetaken ≠ RESET`, given that
per-form decode-execute keeps it from the `I`-states where it runs (`hDec`, item 1). Every other
    callee of the cycle
is discharged by the generated `BttKeep` lemmas. -/
theorem bttPreserved_at_a64 {P I E : State → Prop} (hR : CycleInv P I E)
    (hDec : ∀ w t, I t → KeepsBtt (__DecodeExecute (real := real) .__A64 w : SailM Unit) t)
        (s : State) (hs : P s) :
    BttNotReset
        (Kit.Core.ObservationFrame.stateOf ((__TopLevel (real := real) () : SailM Unit) s)).regs :=
            by
  obtain ⟨offI, -, -, bttI, entryI, drawsI, noIntI, -⟩ := (cycleInv_iff P I E).1 hR
  rw [topLevel_userBody cycleSplit userStep s (offI s (entryI s hs))]
  refine (?_ : KeepsBtt _ s) (bttI s (entryI s hs))
  refine keeps_bindI (toKeeps cycleDrawsK s) fun req t1 h1 => ?_
  have i1 := drawsI s req t1 hs h1
  refine keeps_tryCatchI ?_ fun ex t => toKeeps (topHandlerK ex) t
  refine keeps_bindI (toKeeps (tpiK req) t1) fun taken t2 h2 => ?_
  cases taken
  · have i2 := noIntI req t1 t2 i1 h2
    have hb : (BEq.beq (Register.Branchtypetaken.get t2.regs) BranchType.BranchType_RESET) = false
        :=
      by
      have h := bttI t2 (entryI t2 i2)
      unfold BttNotReset at h
      revert h
      show ¬Register.Branchtypetaken.get t2.regs = _ → _
      cases Register.Branchtypetaken.get t2.regs <;> intro h <;> first | rfl | exact absurd rfl h
    refine keeps_bindI (x := (readReg Register.Branchtypetaken : SailM BranchType))
      (fun hb' => by rw [show (readReg Register.Branchtypetaken : SailM BranchType) t2 = .ok _ t2 from rfl]; exact hb')
      fun w t3 h3 => ?_
    injection h3 with hw ht
    subst hw ht
    rw [show (Register.Branchtypetaken.get t2.regs == BranchType.BranchType_RESET) = false from hb]
    simp only [Bool.false_eq_true, ite_false]
    exact userBody_bttAt_a64 hR hDec t2 i2
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    exact toKeeps (pureK ()) t2
/-- Branch-type preservation, with a decoder premise for all encodings. -/
theorem bttPreserved_at {P I E : State → Prop} (hR : CycleInv P I E)
    (hDec : ∀ enc w t, I t → KeepsBtt (__DecodeExecute (real := real) enc w : SailM Unit) t)
        (s : State) (hs : P s) :
    BttNotReset
        (Kit.Core.ObservationFrame.stateOf ((__TopLevel (real := real) () : SailM Unit) s)).regs :=
  bttPreserved_at_a64 hR (hDec .__A64) s hs

end

end IsaWitness.Std.UserView.Btt
