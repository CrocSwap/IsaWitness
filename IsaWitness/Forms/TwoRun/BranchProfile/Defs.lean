/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
open IsaWitness.ModelIface.Model
open IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- OPEN premise: the profiling calls are two-run related at `L`.

Locations it needs public (syntactic over-approximation from the model source: the registers read
by `SPEBranch__1`, `BRBEBranch` and their callees to depth 4, exception paths excluded; to be
confirmed by the reads-frame). If any is secret, `ProfilePair` can fail.
* SPE: `PMSCR_EL1`, `PMSCR_EL2`, `PMSIDR_EL1`, `PMBLIMITR_EL1`, `PMBSR_EL1`, `MDCR_EL2`,
  `MDCR_EL3`, `HCR_EL2`, `SCR_EL3`, `SCR`, `PSTATE`, `FeatureImpl`, and the sample state
  `SPESampleAddress`, `SPESampleAddressValid`, `SPESampleEvents`, `SPESampleInFlight`,
  `SPESamplePreviousBranchAddress`, `SPESamplePreviousBranchAddressValid`, `SPESampleSubclass`.
* BRBE: `BRBCR_EL1`, `BRBCR_EL2`, `BRBFCR_EL1`, `BRBIDR0_EL1`, `NUM_BRBE_RECORDS`, the record
  banks `Records_INF`, `Records_SRC`, `Records_TGT`, `__last_branch_valid`, `_PC`, `TSTATE`,
  `CTR_EL0`, `SDCR`, the timestamp and cycle sources `__cycle_count`, `__last_cycle_count`, the
  PMU state `PMCR_EL0`, `PMCCFILTR_EL0`, `PMCNTENSET_EL0`, `PMEVTYPER_EL0`, `_PMEVTYPER`,
  `PMICFILTR_EL0`, `PMICNTR_EL0`, `PMOVSCLR_EL0`, `PMOVSSET_EL0`, `PMUEventAccumulator`,
  `NUM_PMU_COUNTERS`, and the implementation parameters `__supported_pa_size`,
  `__block_bbm_implemented`, `__max_implemented_sveveclen`, `__max_implemented_smeveclen`,
  `__has_sve_extended_bf16`.
The cycle and PMU counters are the reason a timing-dependent value could break the pair: a claim
using these rules on an SPE/BRBE configuration must keep them public (or disable recording at
EL0, which the discharge would then use instead). -/
@[expose] def ProfilePair (er : Event → Event) (L : Lab) : Prop := CallsPair er [.profile] L

/-- BTYPE clear and FEAT_GCS not implemented (SPE and BRBE unconstrained). -/
@[expose] def ProfInv (r : Regs) : Prop := r.PSTATE.BTYPE = 0#2 ∧ featureAt r .FEAT_GCS = false

/-- `Quiet`, plus `bits` draws and profiling calls. -/
inductive QuietP (I : Regs → Prop) : Prog → Prop where
  | done : QuietP I .done
  | setRegs {g fp k} : QuietP I k → QuietP I (.setRegs g fp k)
  | bump {site k} : QuietP I k → QuietP I (.bump site k)
  | skip {ks k} : QuietP I k → QuietP I (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, QuietP I (k v)) → QuietP I (.peek f k)
  | test {c t e} : QuietP I t → QuietP I e → QuietP I (.test c t e)
  | testF {c t e} : (∀ s : State, I s.regs → c s = false) → QuietP I e →
      QuietP I (.test c t e)
  | testT {c t e} : (∀ s : State, I s.regs → c s = true) → QuietP I t →
      QuietP I (.test c t e)
  | raise {e} : QuietP I (.raise e)
  | chooseBits {site n k} : (∀ v, QuietP I (k v)) → QuietP I (.choose site (.bits n) k)
  | profile {α} {c : State → Call α} {k} : (∀ s, (c s).kind = .profile) →
      (∀ v, QuietP I (k v)) → QuietP I (.call c k)

end IsaWitness.Forms.TwoRun
