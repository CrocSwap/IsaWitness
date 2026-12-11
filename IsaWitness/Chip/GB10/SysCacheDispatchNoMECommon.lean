/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SysCacheDispatch
public import IsaWitness.Chip.GB10.SystemNoMEFrame
public import IsaWitness.Chip.GB10.CacheInstructionNoME
import all IsaWitness.Chip.GB10.CacheInstructionNoME
import all IsaWitness.Chip.GB10.CacheMemZeroNoME
import all IsaWitness.Chip.GB10.SysCacheQueryNoME
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Forms.AddSubShift.Core
import all IsaWitness.Chip.GB10.SystemNoMEFrame
import all IsaWitness.Chip.GB10.SysCacheDispatch
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

/-! Shared helpers of the cache-maintenance NoME checks (split from `SysCacheDispatchNoME`). -/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Exception IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000


private def NoMEFrom {α : Type} (base : State) (action : SailM α) : Prop :=
  ∀ s, s.regs = base.regs → NoME action s

private theorem bindOperand {α : Type} (base : State) (rt : BitVec 5) (k : BitVec 64 → SailM α)
    (tail : NoMEAt base (k (rd64 rt base.regs))) :
    NoMEAt base (X_read (rt.toNat : Int) 64 >>= k) := by
  intro s regs mem
  have result := IsaWitness.Std.Regs.x_read64_total_spec rt.toNat s rt.isLt
  have actual : X_read (rt.toNat : Int) 64 s = .ok (rd64 rt base.regs) s := by
    simpa only [rd64, regs] using result
  exact noME_bind (noME_of_ok actual) fun value t h => by
    rw [actual] at h
    obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj h
    exact tail s regs mem

def selectedZeroKind (op2 : BitVec 3) : CacheType :=
  if op2 = 1#3 then .CacheType_Data else if op2 = 3#3 then .CacheType_Tag else .CacheType_Data_Tag

/-- The generated wrappers use the VA read from the selected general-purpose register. -/
def NoMESelectedOperations (key : BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3)
    (rt : BitVec 5) (base : State) : Prop :=
  let address := rd64 rt base.regs
  if key.2.2.1 = 4#4 then
    NoMEAt base (AArch64_MemZero address (selectedZeroKind key.2.2.2))
  else if key.2.2.1 = 5#4 then
    NoMEAt base (AArch64_IC__1 address .CacheOpScope_PoU)
  else
    ∀ kind op scope, (scope == CacheOpScope.CacheOpScope_SetWay) = false →
      (scope == CacheOpScope.CacheOpScope_PoE) = false → (scope == CacheOpScope.CacheOpScope_PoPA) = false →
      (op == CacheOp.CacheOp_Invalidate) = false → NoMEAt base (AArch64_DC address kind op scope)

private theorem bindRegister {α β : Type} (base : State) (r : RegisterRef Regs α) (k : α → SailM β)
    (tail : NoMEAt base (k (r.get base.regs))) : NoMEAt base (readReg r >>= k) := by
  intro s regs mem
  have actual : (readReg r : SailM α) s = .ok (r.get base.regs) s := by
    change EStateM.Result.ok (r.get s.regs) s = _
    rw [regs]
  exact noME_bindOfRun actual (tail s regs mem)

private theorem bindEl2 (base : State) (phase : CycleExecReady base) (shape : VheWitnessShape base)
    (k : Bool → SailM Unit) (tail : NoMEAt base (k true)) : NoMEAt base (EL2Enabled () >>= k) := by
  intro s regs mem
  have enabled := executionHost s (Decode.cycleExecReady_sameRegs regs phase) (vheShapeOfRegs regs shape)
  have ran : EL2Enabled () s = .ok true (el2Enabled s).2 := by rw [el2Enabled_run, enabled]
  have frame := el2Enabled_frame s
  exact noME_bindOfRun ran (tail _ (frame.1.trans regs) (frame.2.1.trans mem))

open Lean Elab in
local elab "sysBound " f:ident : tactic => do
  let goal ← Tactic.getMainTarget
  let args := goal.getAppArgs.back!.getAppArgs
  let expected ← realizeGlobalConstNoOverloadWithInfo f
  unless args[args.size - 2]!.getAppFn.isConstOf expected do
    throwError "unexpected bound query"

private theorem cacheSysTrap (base : State) (phase : CycleExecReady base) (latch : ThisInstrA64 base.regs)
    (shape : VheWitnessShape base) (target : BitVec 2) (level : target = EL1 ∨ target = EL2 ∨ target = EL3) :
    NoMEAt base (AArch64_SystemAccessTrap target 24) :=
  fun s regs _ => (FramedNoME.systemTrap base target phase latch shape level s regs).1

/-- `rframe_step` (L2.TopFrame) with binds and branches decomposed before atoms and `quiet_tac` are tried:
the cache dispatch frames are compound condition blocks, on which the atom alternatives only fail. -/
macro "scd_rframe_step" : tactic => `(tactic| first
  | with_reducible assumption
  | refine RegsFrameOk.bindR ?_ (fun _ => ?_)
  | (rw [if_pos (by decide)]) | (rw [if_neg (by decide)])
  | refine RegsFrameOk.iteR ?_ ?_
  | refine RegsFrameOk.mapR _ ?_
  | (refine RegsFrameOk.ofFrameOk ?_; frame_atom)
  | (refine RegsFrameOk.ofFrameOk ?_; refine FrameOk.ofQuiet ?_; quiet_tac; done))

macro "scd_rframe_tac" : tactic => `(tactic| repeat scd_rframe_step)

set_option maxHeartbeats 4000000 in
macro "sys_cache_selected_nme_source" base:ident ph:ident enc:ident shape:ident ops:ident rt:ident el0:ident hcr:ident : tactic =>
  `(tactic| repeat' first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | (sysBound X_read; refine bindOperand $base $rt _ ?_)
        | (sysBound ArmFull.readReg; refine bindRegister $base _ _ ?_)
        | (sysBound EL2Enabled; refine bindEl2 $base $ph $shape _ ?_)
        | (sysBound Bind.bind; rw [bind_assoc])
        | refine bindFrame (by scd_rframe_tac; done) (fun _ => ?_))
    | (simp only [$el0:term, $hcr:term, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, pure_bind])
    | (ev_head ite; apply noMEBranch <;> intro)
    | (ev_head Pure.pure; exact fun _ _ _ => noME_of_ok rfl)
    | (ev_head AArch64_DC; exact $ops _ _ _ rfl rfl rfl rfl)
    | (ev_head AArch64_IC__1; exact $ops)
    | (ev_head AArch64_MemZero; exact $ops)
    | (ev_head sailThrow; exact fun t _ _ => noME_throwUser _ t)
    | (ev_head AArch64_SystemAccessTrap; exact cacheSysTrap $base $ph $enc $shape _ (by decide)))

private def CheckedNoME (key : Key) : Prop :=
  ∀ rt s, CycleExecReady s → ThisInstrA64 s.regs → VheWitnessShape s → NoMESelectedOperations key rt s →
    NoME (Sys.execute (fields key rt)) s

end IsaWitness.Chip.GB10.CacheMaintenance

end
