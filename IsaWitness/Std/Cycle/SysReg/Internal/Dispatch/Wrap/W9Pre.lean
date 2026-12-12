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

private theorem sel_run (s : State) :
    (readReg Register.PMSELR_EL0 : SailM (BitVec 64)) s = .ok (Register.PMSELR_EL0.get s.regs) s := rfl

public theorem ge_pmxev_pre {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (op2 : Int) :
    GE (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (ε := Unit)
          (do
            let w__38 ← (( do
              if ((← do
                   let w__21 ← (( do readReg PMSELR_EL0 ) : SailME Unit (BitVec 64) )
                   let w__22 ← (( do (GetNumEventCounters ()) ) : SailME Unit Int )
                   (pure ((((BitVec.toNat (_get_PMSELR_EL0_Type_SEL w__21)) >b (w__22 -i 1)) : Bool)))) : Bool)
              then (pure true)
              else
                (do
                  if ((← do
                       if ((← do
                            (EL2Enabled ())) : Bool)
                       then
                         (do
                           if ((← do
                                let w__24 ← (( do readReg PSTATE ) : SailME Unit ProcState )
                                (pure (((w__24.EL == EL1) : Bool)))) : Bool)
                           then (pure true)
                           else
                             (do
                               if ((← do
                                    let w__25 ← (( do readReg PSTATE ) : SailME Unit ProcState )
                                    (pure (((w__25.EL == EL0) : Bool)))) : Bool)
                               then
                                 (do
                                   if ((← do
                                        if (((op2 == 2) : Bool) : Bool)
                                        then
                                          (do
                                            let w__26 ← (( do readReg PMUSERENR_EL0 ) : SailME Unit
                                              (BitVec 64) )
                                            let w__27 ← (( do readReg PMUSERENR_EL0 ) : SailME Unit
                                              (BitVec 64) )
                                            (pure (((((_get_PMUSERENR_EL0_Type_ER w__26) +++ (_get_PMUSERENR_EL0_Type_EN
                                                    w__27)) != 0b00#2) : Bool))))
                                        else (pure false)) : Bool)
                                   then (pure true)
                                   else
                                     (do
                                       if (((op2 == 1) : Bool) : Bool)
                                       then
                                         (do
                                           let w__29 ← (( do readReg PMUSERENR_EL0 ) : SailME Unit
                                             (BitVec 64) )
                                           (pure ((((_get_PMUSERENR_EL0_Type_EN w__29) == 1#1) : Bool))))
                                       else (pure false)))
                               else (pure false)))
                       else (pure false)) : Bool)
                  then
                    (do
                      let w__35 ← (( do readReg PMSELR_EL0 ) : SailME Unit (BitVec 64) )
                      let w__36 ← (( do (AArch64_GetNumEventCountersAccessible ()) ) : SailME Unit Int )
                      (pure ((((BitVec.toNat (_get_PMSELR_EL0_Type_SEL w__35)) >b (w__36 -i 1)) : Bool))))
                  else (pure false)) ) : SailME Unit Bool )
            if (w__38 : Bool)
            then
              (do
                let w__39 ← (( do readReg PMSELR_EL0 ) : SailME Unit (BitVec 64) )
                let w__40 ← (( do (GetNumEventCounters ()) ) : SailME Unit Int )
                if (((BitVec.toNat (_get_PMSELR_EL0_Type_SEL w__39)) >b (w__40 -i 1)) : Bool)
                then sailThrow ((Error_Undefined ()))
                else
                  (do
                    (AArch64_SystemAccessTrap EL2 (BitVec.toNat 0x18#8))))
            else (pure (()))) := by
  cases he : SimdAccess.el2At sX.regs with
  | true =>
    repeat' (first
      | refine ge_bind_post ?_ (fun _ => ?_)
      | apply ge_ite
      | exact ge_pure _ (fun _ h => h)
      | exact ge_monadLift (g_of_ps (ps_readReg _))
      | exact ge_monadLift (g_of_ps (okS.ArmFull.Functions.GetNumEventCounters hFp ha64 ()))
      | exact ge_monadLift (g_of_ps ps_el2Enabled)
      | exact ge_monadLift (g_of_ps getNumEventCountersAccessible_ps)
      | exact ge_monadLift (g_of_ps (ps_throw (exception.Error_Undefined ()) (by decide)))
      | exact ge_monadLift (g_of_ps (ps_systemAccessTrap hFp ha64 EL2 24 (by decide)
          (fun _ hu => Or.inr ⟨rfl, (el2Enabled_fst_eq_start hu).trans he⟩))))
  | false =>
    intro s hs
    have he' := (el2Enabled_fst_eq_start hs).trans he
    have hi : ExecInvW W sX (Regime.el2Enabled s).2 :=
      sI_same s _ (Regime.el2Enabled_regs s) (el2Enabled_memG s) (el2Enabled_tagsG s) hs
    cases hc : ((BitVec.toNat (_get_PMSELR_EL0_Type_SEL (Register.PMSELR_EL0.get s.regs))) >b
      (Register.NUM_PMU_COUNTERS.get s.regs -i 1)) <;>
      simp only [ExceptT.run, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift, ExceptT.lift, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, EStateM.bind,
        EStateM.map, Functor.map, pure, ExceptT.pure, EStateM.pure, Regime.el2Enabled_run, num_run, sel_run, he', hc, Bool.false_eq_true, ↓reduceIte]
    · exact hi
    · exact ⟨rfl, le_execW hs⟩
end IsaWitness.Std.Cycle.Proof.SysGen
