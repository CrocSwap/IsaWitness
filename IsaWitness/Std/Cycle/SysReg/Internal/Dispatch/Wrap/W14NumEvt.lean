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

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

/-! `SysGen.okS.GetNumEventCounters` (strong mode), for the `crn14_op3` PMEV read pre-phase (D345). -/

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

theorem getNumEventCounters_eq_readReg :
    GetNumEventCounters () = (readReg Register.NUM_PMU_COUNTERS : SailM Int) := by
  unfold GetNumEventCounters __IMPDEF_integer ImpDefInt
  simp (config := {decide := true}) only [↓reduceIte]

public theorem okS.ArmFull.Functions.GetNumEventCounters {W : Footprint} {sX : IsaWitness.Std.State}
    (_hFp : WriteFpOK W) (_ha64 : sX.regs.PSTATE.nRW = 0#1) (u : Unit) : Ps W sX (GetNumEventCounters u) := by
  cases u
  rw [getNumEventCounters_eq_readReg]
  exact ps_readReg _

/-- **Query bind, early-return form.** The continuation of a lifted `EL2Enabled()` gets the tested value as
`el2At sX.regs = v` (the `GE` analogue of `g_bind_el2Enabled`). -/
public theorem ge_bind_el2Enabled {W : Footprint} {sX : State} {Is Iw E : State → Prop} {ε β : Type}
    {k : Bool → SailME ε β} (hk : ∀ v, SimdAccess.el2At sX.regs = v → GE (ExecInvW W sX) Is Iw E (k v)) :
    GE (ExecInvW W sX) Is Iw E ((monadLift (ArmFull.Functions.EL2Enabled ()) : SailME ε Bool) >>= k) := fun s hs => by
  have hI : ExecInvW W sX (Regime.el2Enabled s).2 :=
    sI_same s _ (Regime.el2Enabled_regs s) (el2Enabled_memG s) (el2Enabled_tagsG s) hs
  have h := hk _ (el2Enabled_fst_eq_start hs).symm _ hI
  show RunOK2E Is Iw E (ExceptT.run (ExceptT.lift (ArmFull.Functions.EL2Enabled ()) >>= k) s)
  first
    | (simp only [ExceptT.run, ExceptT.lift, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, EStateM.bind,
        EStateM.map, Regime.el2Enabled_run]; exact h)
    | (simp only [ExceptT.run, ExceptT.lift, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, bind, EStateM.bind,
        EStateM.map, Functor.map, Regime.el2Enabled_run] at h ⊢; exact h)

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal's program is `x >>= k` with `x` a small term mentioning `EL2Enabled` (cheap guard). -/
elab "w_el2_head" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "no program"
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let x := p.getAppArgs[4]!
  unless x.approxDepth.toNat < 12 && (x.find? (·.isConstOf ``ArmFull.Functions.EL2Enabled)).isSome do
    throwError "not EL2Enabled"

end IsaWitness.Std.Cycle.Proof.SysGen
