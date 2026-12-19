/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelWrite
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelRegime
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelWalk
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelControls
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelAttributes
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelLeaves
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure.WKeep IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak.AtEL
/-- Verbatim from v10 `UserView.Fetch.Internal.FetchCongr` (that module is not in the Step port). -/
private theorem runVal_write {α τ : Type} {r : RegisterRef Regs τ} {f : SailM α} (h : WKeep r f)
    (v : τ) (s : State) : runVal f (W r v s) = runVal f s := by
  have eqRun := run_eq r h v s
  change f (W r v s) = _ at eqRun
  unfold runVal
  rw [eqRun]
  cases f s <;> rfl

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-- Changing only the current EL to the exception target leaves EL20 address
translation unchanged. The regime query itself reads PSTATE.EL. -/
public theorem cfgAt_level (s : State) (user : s.regs.PSTATE.EL = EL0)
    (off : featureAt s.regs .FEAT_RME = false)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (v : BitVec 2) (target : v = EL1 ∨ v = EL2) (va : BitVec 64) :
    cfgAt (W level v s) va = cfgAt s va := by
  have E {α : Type} {f : SailM α} (h : Keep f) : runVal f (W level v s) = runVal f s :=
    runVal_write ((Keep.iff _).1 h) v s
  have tlb : Register.__tlb_enabled.get (W level v s).regs = Register.__tlb_enabled.get s.regs :=
    rfl
  have tcr1 : Register.TCR_EL1.get (W level v s).regs = Register.TCR_EL1.get s.regs := rfl
  have tcr2 : Register.TCR_EL2.get (W level v s).regs = Register.TCR_EL2.get s.regs := rfl
  unfold cfgAt
  rw [regimeLevel s user off host v target, host]
  dsimp only [Bind.bind, Option.bind]
  simp only [E (q_s1en _), E (Known.ArmFull.Functions.EL2Enabled ()), E q_rme, E (wp va),
    E (q_tg _), E (q_poe _ _), E (q_mintx _ _ _ _), E (q_maxtx _), E (q_resmair _), E (q_epd _ _),
    E (q_ttbr va), E q_lpa, E q_pamax, E (q_pasize _ _ _), E (q_dc _), E (q_ic _), E q_impdef,
    E (q_nt _), tlb, tcr1, tcr2]
end IsaWitness.Std.Leak.AtEL
