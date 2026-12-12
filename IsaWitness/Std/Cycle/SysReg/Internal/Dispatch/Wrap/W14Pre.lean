module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Callees.RdAll
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Callees.RdAll
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCounterReadKit
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGpr
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.W2NvVal
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.W14NumEvt

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxHeartbeats 4000000
open Register exception
private theorem num_run (s : State) :
    GetNumEventCounters () s = .ok (Register.NUM_PMU_COUNTERS.get s.regs) s := by
  rw [getNumEventCounters_eq_readReg]
  rfl

public theorem ge_counter_pre {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (crm op2 : Int) :
    GE (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (ε := Unit)
    (do
      let w__17 ← (( do
        if ((← do
             let w__2 ← (( do (GetNumEventCounters ()) ) : SailME Unit Int )
             (pure ((((BitVec.toNat ((integer_subrange crm 1 0) +++ (integer_subrange op2 2 0))) >b (w__2 -i 1)) : Bool)))) : Bool)
        then (pure true)
        else
          (do
            if ((← do
                 if ((← do
                      (EL2Enabled ())) : Bool)
                 then
                   (do
                     if ((← do
                          let w__4 ← (( do readReg PSTATE ) : SailME Unit ProcState )
                          (pure (((w__4.EL == EL1) : Bool)))) : Bool)
                     then (pure true)
                     else
                       (do
                         if ((← do
                              let w__5 ← (( do readReg PSTATE ) : SailME Unit ProcState )
                              (pure (((w__5.EL == EL0) : Bool)))) : Bool)
                         then
                           (do
                             if ((← do
                                  if ((((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2)) == 0b10#2) : Bool) : Bool)
                                  then
                                    (do
                                      let w__6 ← (( do readReg PMUSERENR_EL0 ) : SailME Unit
                                        (BitVec 64) )
                                      let w__7 ← (( do readReg PMUSERENR_EL0 ) : SailME Unit
                                        (BitVec 64) )
                                      (pure (((((_get_PMUSERENR_EL0_Type_ER w__6) +++ (_get_PMUSERENR_EL0_Type_EN
                                              w__7)) != 0b00#2) : Bool))))
                                  else (pure false)) : Bool)
                             then (pure true)
                             else
                               (do
                                 if ((((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2)) == 0b11#2) : Bool) : Bool)
                                 then
                                   (do
                                     let w__9 ← (( do readReg PMUSERENR_EL0 ) : SailME Unit
                                       (BitVec 64) )
                                     (pure ((((_get_PMUSERENR_EL0_Type_EN w__9) == 1#1) : Bool))))
                                 else (pure false)))
                         else (pure false)))
                 else (pure false)) : Bool)
            then
              (do
                let w__15 ← (( do (AArch64_GetNumEventCountersAccessible ()) ) : SailME Unit Int )
                (pure ((((BitVec.toNat ((integer_subrange crm 1 0) +++ (integer_subrange op2 2 0))) >b (w__15 -i 1)) : Bool))))
            else (pure false)) ) : SailME Unit Bool )
      if (w__17 : Bool)
      then
        (do
          let w__18 ← (( do (GetNumEventCounters ()) ) : SailME Unit Int )
          if (((BitVec.toNat ((integer_subrange crm 1 0) +++ (integer_subrange op2 2 0))) >b (w__18 -i 1)) : Bool)
          then sailThrow ((Error_Undefined ()))
          else
            (do
              (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8))))
      else (pure (()))) := by
  cases he : SimdAccess.el2At sX.regs with
  | true =>
    repeat' sys_step
    exact ge_monadLift (g_of_ps (ps_throw (exception.Error_Undefined ()) (by decide)))
  | false =>
    intro s hs
    have he' := (el2Enabled_fst_eq_start hs).trans he
    have hi : ExecInvW W sX (Regime.el2Enabled s).2 :=
      sI_same s _ (Regime.el2Enabled_regs s) (el2Enabled_memG s) (el2Enabled_tagsG s) hs
    cases hc : ((BitVec.toNat ((integer_subrange crm 1 0) +++ (integer_subrange op2 2 0))) >b
      (Register.NUM_PMU_COUNTERS.get s.regs -i 1)) <;>
      simp only [ExceptT.run, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, EStateM.bind,
        EStateM.map, Functor.map, pure, ExceptT.pure, EStateM.pure, Regime.el2Enabled_run, num_run, he', hc, Bool.false_eq_true, ↓reduceIte]
    · exact hi
    · exact ⟨rfl, le_execW hs⟩
end IsaWitness.Std.Cycle.Proof.SysGen
