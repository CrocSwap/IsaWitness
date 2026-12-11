/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Branch.CompareCore
public import IsaWitness.Std.Kit.FeatureGate
public import IsaWitness.Std.Model.Agree
public import IsaWitness.Std.Forms.System.TimedWaitBody.Defs
import all IsaWitness.Std.Forms.System.TimedWaitBody.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std
namespace IsaWitness.Std.Forms.System.TimedWaitBody

set_option autoImplicit false

private theorem wait_reads (interrupt : Bool) (timeout : BitVec 64) : (wait interrupt timeout).Reads reads :=
  .call (fun _ _ _ => rfl) (fun _ => .done)

theorem prog_reads (interrupt : Bool) (rd : BitVec 5) : (prog interrupt rd).Reads reads := by
  apply Prog.Reads.peek
  · intro r t agree
    unfold Forms.Branch.Compare.gprValue
    split
    · rename_i index
      apply agree_gpr agree ⟨rd.toNat, index⟩
      exact List.mem_append_right _ (List.mem_map_of_mem (by simp))
    · rfl
  · intro timeout
    apply Prog.Reads.test
    · intro s t agree
      have he := congrArg (Register._EDSCR.get) (agree (.bBitVec_32 ._EDSCR) (by decide))
      have hm := congrArg (Register.MDCCSR_EL0.get) (agree (.bBitVec_64 .MDCCSR_EL0) (by decide))
      change Register._EDSCR.get s.regs = Register._EDSCR.get t.regs at he
      change Register.MDCCSR_EL0.get s.regs = Register.MDCCSR_EL0.get t.regs at hm
      simp only [haltedAt, he, hm]
    · apply Prog.Reads.choose
      intro skip
      cases skip
      · exact wait_reads _ _
      · exact .raise (fun _ _ _ => rfl)
    · exact wait_reads _ _

private theorem readTimeout (rd : BitVec 5) (s : State) :
    X_read (rd.toNat : Int) 64 s = .ok (Forms.Branch.Compare.gprValue rd.toNat s.regs) s := by
  have h := Forms.Branch.Compare.operand_run 1#1 rd.toNat s (by exact rd.isLt)
  cases eq : X_read (rd.toNat : Int) 64 s <;>
    simp (config := {decide := true}) [Forms.Branch.Compare.operand, Forms.Branch.Compare.size, eq,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq] at h ⊢
  exact h

private def waitModel (interrupt : Bool) (timeout : BitVec 64) : SailM Unit :=
  if interrupt then Hint_WFI timeout.toNat .WFxType_WFIT
  else Hint_WFE timeout.toNat .WFxType_WFET

private theorem wait_run (interrupt : Bool) (timeout : BitVec 64) (s : State) :
    (wait interrupt timeout).run s = waitModel interrupt timeout s := by
  cases interrupt <;>
    simp only [wait, Prog.run_call, Prog.run_done, Call.run, UserSysOp.run,
      waitModel, Bool.false_eq_true, ↓reduceIte, EStateM.bind]
  · cases h : Hint_WFE timeout.toNat .WFxType_WFET s <;> rfl
  · cases h : Hint_WFI timeout.toNat .WFxType_WFIT s <;> rfl

private theorem haltedWait_run (interrupt : Bool) (timeout : BitVec 64) (s : State) :
    (onHalt interrupt timeout).run s =
      EStateM.bind (ConstrainUnpredictableBool .Unpredictable_WFxTDEBUG)
        (fun skip => if skip then (EndOfInstruction () >>= fun _ => waitModel interrupt timeout)
          else waitModel interrupt timeout) s := by
  simp only [onHalt, Prog.run_choose, ConstrainUnpredictableBool, Undef.run, occLabel_run,
    bind, EStateM.bind]
  cases h : undefined_bool_at (nextLabel 514 s) () (bumpState 514 s) with
  | error e t => rfl
  | ok skip t =>
    cases skip
    · exact wait_run interrupt timeout t
    · rfl

theorem prog_run (interrupt : Bool) (rd : BitVec 5) (s : State) :
    (prog interrupt rd).run s =
      (if interrupt then execute_aarch64_instrs_system_sysinstwithreg_wfit rd.toNat
       else execute_aarch64_instrs_system_sysinstwithreg_wfet rd.toNat) s := by
  cases interrupt <;> cases h : haltedAt s.regs <;>
    simp only [prog, Prog.run_peek, Prog.run_test, execute_aarch64_instrs_system_sysinstwithreg_wfit,
      execute_aarch64_instrs_system_sysinstwithreg_wfet, readTimeout, halted_run, bind, EStateM.bind,
      Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, h]
  · exact wait_run false _ _
  · exact haltedWait_run false _ _
  · exact wait_run true _ _
  · exact haltedWait_run true _ _

end IsaWitness.Std.Forms.System.TimedWaitBody
