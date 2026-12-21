/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.CallNoSeeDefs
public import IsaWitness.ModelIface.Step.Cycle.Internal.CallNoSeeDisp
public import IsaWitness.ModelIface.Step.Cycle.Internal.CallNoSeeWait
public import IsaWitness.ModelIface.Core.Tools.NoUser


/-!
# Calls never raise `Error_See` (D989, v10 `S3CallNoSee`)

Proves `NoUserBut NotSee` for `FailTransaction`, `AArch64_CheckSystemAccess`, `MSR` PSTATE fields,
hints, and timed waits via `source_no_user`, and assembles `callRun_noSee` parameterized on the
named D812 residual `ModelCallsNoSee` (sysReg / sysInstr / mem roots).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser

namespace IsaWitness.ModelIface.Step.CallNoSee
set_option autoImplicit false

public section


/-! ## Proven roots -/

source_no_user failTransaction_noSee :

  fun x0 x1 => FailTransaction x0 x1 allowing NotSee

source_no_user checkSystemAccess_noSee :

  fun x0 x1 x2 x3 x4 x5 x6 => AArch64_CheckSystemAccess x0 x1 x2 x3 x4 x5 x6 allowing NotSee

source_no_user cpsr_noSee :

  fun x0 x1 => execute_aarch64_instrs_system_register_cpsr x0 x1 allowing NotSee



/-! ## Named residual (D812 / decision 134) -/


/-! ## Assembly -/

theorem barrier_noSee (b : Arch.barrier) :
    NoUserBut NotSee (PreSail.sail_barrier b : SailM Unit) := by
  intro s e t h
  simp [PreSail.sail_barrier, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet] at h


theorem barrierExt_noSee {β : Type} [Repr β] (b : β) :
    NoUserBut NotSee (PreSail.sail_barrier_ext b : SailM Unit) := by
  intro s e t h
  simp [PreSail.sail_barrier_ext, PreSail.logEvent, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet] at h


theorem memRun_noSee (hM : ModelCallsNoSee) : ∀ {α : Type} (c : Mem.Call α), NoUserBut NotSee c.run
  | _, .read va size acc => hM.memRead va size acc
  | _, .readP va size acc p => hM.memReadP va size acc p
  | _, .write va size acc v => hM.memSet va size acc v
  | _, .writeP va size acc p v => hM.memSetP va size acc p v
  | _, .writePO va size acc p hi v => hM.memSetPO va size acc p hi v
  | _, .atomic va cmp op acc => hM.memAtomic va cmp op acc
  | _, .atomicRCW va cmp op acc => hM.memAtomicRCW va cmp op acc
  | _, .tagRead va acc => hM.memTagRead va acc
  | _, .tagWrite va acc tag => hM.memTagSet va acc tag
  | _, .load64B va acc => hM.memLoad64B va acc
  | _, .store64B va v acc => hM.memStore64B va v acc
  | _, .store64BRet va v acc => hM.memStore64BWithRet va v acc
  | _, .setExclusive va size => hM.setExclusiveMonitors va size
  | _, .exclusivePass va size => hM.exclusiveMonitorsPass va size
  | _, .gcsPush v => hM.addGCSRecord v
  | _, .gcsPop v kind => hM.loadCheckGCSRecord v kind


theorem sysRun_noSee (hM : ModelCallsNoSee) : ∀ op : SysOp, NoUserBut NotSee op.run
  | .accessCheck a b c d e f g => checkSystemAccess_noSee a b c d e f g
  | .writePState f o => cpsr_noSee f o
  | .instr a b c d e t => hM.sysInstr a b c d e t
  | .instrR a b c d e t => hM.sysInstrWithResult a b c d e t
  | .instr128 a b c d e t t2 => hM.sysInstr128 a b c d e t t2
  | .read a b c d e t => hM.sysRegRead a b c d e t
  | .write a b c d e t => hM.sysRegWrite a b c d e t
  | .read128 a b c d e t t2 => hM.sysRegRead128 a b c d e t t2
  | .write128 a b c d e t t2 => hM.sysRegWrite128 a b c d e t t2


theorem userSysRun_noSee (hM : ModelCallsNoSee) : ∀ op : UserSysOp, NoUserBut NotSee op.run
  | .read _ _ => nu_bind _ _ (checkSystemAccess_noSee _ _ _ _ _ _ _) fun _ =>
      hM.registerSystem _ _ _ _ _ _ _
  | .write _ _ => nu_bind _ _ (checkSystemAccess_noSee _ _ _ _ _ _ _) fun _ =>
      hM.registerSystem _ _ _ _ _ _ _
  | .keyed _ _ => nu_bind _ _ (checkSystemAccess_noSee _ _ _ _ _ _ _) fun _ =>
      hM.registerSystem _ _ _ _ _ _ _
  | .dcZva _ => nu_bind _ _ (checkSystemAccess_noSee _ _ _ _ _ _ _) fun _ =>
      hM.sysops _ _ _ _ _ _ _
  | .msrImm _ _ _ f o => nu_bind _ _ (checkSystemAccess_noSee _ _ _ _ _ _ _) fun _ =>
      cpsr_noSee f o
  | .hint op => hints_noSee op
  | .timedWait (.event _) => hintWFE_noSee _ _
  | .timedWait (.interrupt _) => hintWFI_noSee _ _


theorem callRun_noSee (hM : ModelCallsNoSee) :
    ∀ {α : Type} (c : Call α), c.kind ≠ .query → NoUserBut NotSee c.run
  | _, .mem c, _ => memRun_noSee hM c
  | _, .exc e, _ => excRun_noSee e
  | _, .barrier b, _ => barrier_noSee b
  | _, .barrierExt b, _ => barrierExt_noSee b
  | _, .sys op, _ => sysRun_noSee hM op
  | _, .userSys op, _ => userSysRun_noSee hM op
  | _, .profile op, _ => profRun_noSee op
  | _, .debug op, _ => debugRun_noSee op
  | _, .failDsbTransaction, _ => failTransaction_noSee _ _
  | _, .pac op, _ => pacRun_noSee op
  | _, .query _, h => absurd rfl h
  | _, .defect d, _ => defectRun_noSee d


/-- Discharges `SeeRetryInv.PrimNoSee.call` from `ModelCallsNoSee`. -/
theorem primNoSee_call (hM : ModelCallsNoSee) {α : Type} (c : Call α) (hq : c.kind ≠ .query)
    (s t : State) (e : exception) (h : c.run s = .error (.User e) t) : IsSEE e = false :=
  isSEE_false_of_notSee (callRun_noSee hM c hq s e t h)


end
end IsaWitness.ModelIface.Step.CallNoSee
