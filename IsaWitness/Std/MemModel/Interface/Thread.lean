/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Cat.AArch64

/-!
# Thin Foundational Interface for Single-PE & Conformance Obligations (Rule 7)

Definitions ONLY (zero proofs, zero tactics, 100% chip-agnostic per D1629) so
`IsaWitness.Std.MemModel.Bridge.*` can import `SinglePEExec`, `Sequential`,
`HwRun`, `Realizes`, `Conforms`, and the `O-B3a`/`O-B3b`/`O-B3c`/`O-Linux`
obligation definitions without pulling in proof modules.
-/

namespace IsaWitness.Std.MemModel.SinglePE

set_option autoImplicit false
@[expose] public section

variable {E : Type} (v : Variant) (ex : CandidateExec E)

/-- Non-init events belong to the single PE (`tid.isSome`). -/
def isPE (e : E) : Prop := (ex.ev e).tid.isSome = true

/-- Init events have `tid = none` (`IW`). -/
def isInit (e : E) : Prop := (ex.ev e).tid = none

/-- Structural characterization of a single-PE EL0 execution. -/
structure SinglePEExec where
  one_thread : ∀ a b, isPE ex a → isPE ex b → (ex.ev a).tid = (ex.ev b).tid
  po_pe : ∀ a b, ex.po a b → isPE ex a ∧ isPE ex b
  po_irrefl : Irreflexive ex.po
  po_trans : Transitive ex.po
  po_total_m : ∀ a b, isPE ex a → isPE ex b →
    ex.Exp a → ex.M a → ex.Exp b → ex.M b →
    a ≠ b → ex.po a b ∨ ex.po b a
  rf_total : ∀ r, ex.R r → ∃ w, ex.rf w r
  rf_val : ∀ w r, ex.rf w r → (ex.ev w).val = (ex.ev r).val
  init_co_min : ∀ a b, ex.co a b → isPE ex b
  init_co_lt_pe : ∀ iw w, isInit ex iw → isPE ex w → ex.W iw → ex.W w →
    ex.locRel v iw w → ex.co iw w
  read_pe : ∀ r, ex.R r → isPE ex r
  init_is_w : ∀ a, isInit ex a → ex.W a
  no_tag : ∀ a, ¬ ex.Tag a
  all_exp_m : ∀ a, ex.M a → ex.Exp a
  sm_pe : ∀ a b, ex.sm a b → (isPE ex a ↔ isPE ex b)
  /-- Strict execution order on PE events extending `po`, `iico*`, `rmw`, and `sm`-closed. -/
  ord : Rel E
  ord_irrefl : Irreflexive ord
  ord_trans : Transitive ord
  ord_pe : ∀ a b, ord a b → isPE ex a ∧ isPE ex b
  po_sub_ord : Included ex.po ord
  iicoData_sub_ord : Included ex.iicoData ord
  iicoCtrl_sub_ord : Included ex.iicoCtrl ord
  iicoOrder_sub_ord : Included ex.iicoOrder ord
  rmw_sub_ord : Included ex.rmw ord
  sm_comp_ord : ∀ a b c, ord a b → ex.sm b c → ord a c

/-- Sequential memory semantics for a single-PE execution along `po`. -/
structure Sequential : Prop where
  co_iff_po : ∀ w₁ w₂, isPE ex w₁ → isPE ex w₂ →
    ex.Exp w₁ → ex.W w₁ → ex.Exp w₂ → ex.W w₂ →
    Cat.sameLoc v ex w₁ w₂ → ex.locRel v w₁ w₂ → w₁ ≠ w₂ →
    (ex.co w₁ w₂ ↔ ex.po w₁ w₂)
  no_future_rf : ∀ r w, ex.Exp r → ex.R r → ex.Exp w → ex.W w →
    ex.po r w → Cat.sameLoc v ex r w → ¬ ex.rf w r
  no_rmw_self_rf : ∀ r w, ex.Exp r → ex.R r → ex.Exp w → ex.W w →
    ex.rmw r w → ¬ ex.rf w r
  exists_rf : ∀ r, ex.Exp r → ex.R r → ∃ w, ex.rf w r
  no_stale_rf : ∀ w₁ w₂ r, ex.Exp w₂ → ex.W w₂ → ex.Exp r → ex.R r →
    ex.po w₂ r → Cat.sameLoc v ex w₂ r → ex.rf w₁ r → ¬ ex.co w₁ w₂

end
end IsaWitness.Std.MemModel.SinglePE

namespace IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-- Abstract hardware run record (chip-agnostic, aligned with OSWitness `RealRun`
    at the event-trace boundary; refined by AX-bridge `O-B3a`). -/
structure HwRun where
  /-- Event carrier of the run. -/
  carrier : Type
  /-- Candidate execution extracted by the architectural thread semantics. -/
  exec : CandidateExec carrier
  /-- Single-threaded run predicate (aligned with `OSWitness.Deploy.SingleThread`). -/
  singleThreaded : Prop

/-- Named L1 realization predicate (`O-B3a`; content refined by AX-bridge):
    `ex` realizes run `x` under `v` when `ex` is `x.exec` and well-formed. -/
def Realizes (v : Variant) (x : HwRun) (ex : CandidateExec x.carrier) : Prop :=
  ex = x.exec ∧ ex.WellFormed v

/-- **C2 Generic L1 Hardware Conformance Premise** (D1629/D1631, statement only,
    no axiom, chip-agnostic): for any admissible chip config `C` and deployment
    execution predicate `Executes` (opaque parameter, G-exec-gated in OSWitness),
    every executed run is realized by a `Cat.Consistent C.variant` execution. -/
def Conforms (C : ChipMemConfig) (Executes : HwRun → Prop) : Prop :=
  ∀ x : HwRun, Executes x →
    ∃ ex : CandidateExec x.carrier,
      Realizes C.variant x ex ∧ Cat.Consistent C.variant ex

/-- **OPEN Obligation O-B3a (AX-bridge)**: the abstract `HwRun` / `Realizes`
    interface faithfully refines `OSWitness.Deploy.RealRun` for every executed
    run under `v`. -/
def BridgeRealizesObligation (v : Variant) (Executes : HwRun → Prop) : Prop :=
  ∀ x : HwRun, Executes x → Realizes v x x.exec

/-- **OPEN Obligation O-B3b (AX-bridge)**: a single-threaded executed run
    satisfies `SinglePE.SinglePEExec C.variant x.exec`. -/
def BridgeSinglePEObligation (v : Variant) (Executes : HwRun → Prop) : Prop :=
  ∀ x : HwRun, Executes x → x.singleThreaded → Nonempty (SinglePE.SinglePEExec v x.exec)

/-- **OPEN Obligation O-B3c (AX-bridge)**: sequential execution of `x.exec`
    reproduces whole Sail user cycles (`UserCycleSCRun`). -/
def BridgeUserSCRunObligation (v : Variant) (UserCycleSCRun : HwRun → Prop) : Prop :=
  ∀ x : HwRun, SinglePE.Sequential v x.exec → UserCycleSCRun x

/-- **OPEN Obligation O-Linux (OSWitness)**: Linux kernel/env atomicity
    combines whole Sail user cycles with atomic kernel/env steps to discharge
    the target `SeqAArch64Memory` conclusion. -/
def LinuxStepAtomicityObligation (Executes UserCycleSCRun SeqAArch64Memory : HwRun → Prop) : Prop :=
  ∀ x : HwRun, Executes x → x.singleThreaded → UserCycleSCRun x → SeqAArch64Memory x


/-! ## Observed-Trace Conformance Interface (`HwTrace`, A1 / HIGH-B3h)

Refines `HwRun` by separating the execution's structural skeleton (`base`,
carrying events, write values, `po`, `co`, `rmw`, `amo`, `lxsx`, `sm`,
`iico*`) from the hardware's observed read values (`obs : carrier → BitVec 64`;
values of `obs` on non-read events are ignored). `rf` is existential in
`RealizesTrace` and constrained by `rf_val` and `WellFormed v`, keeping `co`
fixed to `base.co` (A1).
-/

/-- Observed hardware-trace run refining `HwRun` (A1). -/
structure HwTrace where
  carrier : Type
  base : CandidateExec carrier
  /-- Hardware-observed read values (`obs e` is ignored when `!(base.ev e).isR`). -/
  obs : carrier → BitVec 64
  singleThreaded : Prop

/-- Realization of observed trace `tr` under variant `v`:
    `ex` matches `tr.base` on all event metadata, write values, `po`, `co`,
    `rmw`, `amo`, `lxsx`, `sm`, `iico*`, takes `val := tr.obs e` on read
    events, has an existential `rf` satisfying `rf_val`, and is `WellFormed v`. -/
def RealizesTrace (v : Variant) (tr : HwTrace) (ex : CandidateExec tr.carrier) : Prop :=
  (∀ e, ex.ev e =
    if (tr.base.ev e).isR then { tr.base.ev e with val := tr.obs e } else tr.base.ev e) ∧
  ex.po = tr.base.po ∧ ex.co = tr.base.co ∧ ex.rmw = tr.base.rmw ∧
  ex.amo = tr.base.amo ∧ ex.lxsx = tr.base.lxsx ∧ ex.sm = tr.base.sm ∧
  ex.iicoData = tr.base.iicoData ∧ ex.iicoCtrl = tr.base.iicoCtrl ∧
  ex.iicoOrder = tr.base.iicoOrder ∧
  (∀ w r, ex.rf w r → (ex.ev w).val = (ex.ev r).val) ∧
  ex.WellFormed v

/-- Generic L1 hardware conformance over observed traces `HwTrace` (A1). -/
def ConformsTrace (C : ChipMemConfig) (Executes : HwTrace → Prop) : Prop :=
  ∀ tr : HwTrace, Executes tr →
    ∃ ex : CandidateExec tr.carrier,
      RealizesTrace C.variant tr ex ∧ Cat.Consistent C.variant ex

/-- **OPEN Obligation O-B3b (observed trace)**: any realizing execution of a
    single-threaded executed trace satisfies `SinglePE.SinglePEExec`. -/
def BridgeTraceSinglePEObligation (v : Variant) (Executes : HwTrace → Prop) : Prop :=
  ∀ (tr : HwTrace) (ex : CandidateExec tr.carrier),
    Executes tr → tr.singleThreaded → RealizesTrace v tr ex →
    Nonempty (SinglePE.SinglePEExec v ex)

/-- **OPEN Obligation O-B3c (observed trace)**: sequentiality of a realizing
    execution implies `UserCycleSCRun tr` (observed read values equal Sail replay). -/
def BridgeTraceUserSCRunObligation (v : Variant) (UserCycleSCRun : HwTrace → Prop) : Prop :=
  ∀ (tr : HwTrace) (ex : CandidateExec tr.carrier),
    RealizesTrace v tr ex → SinglePE.Sequential v ex → UserCycleSCRun tr

/-- **OPEN Obligation O-Linux (observed trace)**: Linux kernel/env atomicity
    combines whole Sail user cycles with atomic kernel/env steps to discharge
    `SeqAArch64Memory tr`. -/
def LinuxTraceStepAtomicityObligation
    (Executes UserCycleSCRun SeqAArch64Memory : HwTrace → Prop) : Prop :=
  ∀ tr : HwTrace, Executes tr → tr.singleThreaded → UserCycleSCRun tr → SeqAArch64Memory tr

/-- Realization of observed trace `tr` under variant `v`, adding `rf` totality
    on reads (every read event has an `rf` source, matching herd candidate
    executions and required for `SinglePE.SinglePEExec.rf_total` / O-B3b). -/
def RealizesTraceV2 (v : Variant) (tr : HwTrace) (ex : CandidateExec tr.carrier) : Prop :=
  RealizesTrace v tr ex ∧ (∀ r, ex.R r → ∃ w, ex.rf w r)

/-- Generic L1 hardware conformance over observed traces with `rf`-total
    realizing executions (`RealizesTraceV2`). -/
def ConformsTraceV2 (C : ChipMemConfig) (Executes : HwTrace → Prop) : Prop :=
  ∀ tr : HwTrace, Executes tr →
    ∃ ex : CandidateExec tr.carrier,
      RealizesTraceV2 C.variant tr ex ∧ Cat.Consistent C.variant ex

/-- **OPEN Obligation O-B3b (observed trace, V2)**: any `rf`-total realizing
    execution of a single-threaded executed trace satisfies
    `SinglePE.SinglePEExec`. -/
def BridgeTraceSinglePEObligationV2 (v : Variant) (Executes : HwTrace → Prop) : Prop :=
  ∀ (tr : HwTrace) (ex : CandidateExec tr.carrier),
    Executes tr → tr.singleThreaded → RealizesTraceV2 v tr ex →
    Nonempty (SinglePE.SinglePEExec v ex)

/-- **OPEN Obligation O-B3c (observed trace, V2)**: sequentiality of an
    `rf`-total realizing execution implies `UserCycleSCRun tr`. -/
def BridgeTraceUserSCRunObligationV2 (v : Variant) (UserCycleSCRun : HwTrace → Prop) : Prop :=
  ∀ (tr : HwTrace) (ex : CandidateExec tr.carrier),
    RealizesTraceV2 v tr ex → SinglePE.Sequential v ex → UserCycleSCRun tr

end
end IsaWitness.Std.MemModel.Conformance
