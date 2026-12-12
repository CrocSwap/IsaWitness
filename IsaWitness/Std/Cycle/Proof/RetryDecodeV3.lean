module
public import IsaWitness.Std.Cycle.Proof.RetryNoDataV3
public import IsaWitness.Std.Model.EndOfDecode
import all IsaWitness.Std.Cycle.Proof.S3SeeRetryCertF
import all IsaWitness.Std.Model.BtiStep.Defs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

private theorem decode_end (s : State) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa : featureAt s.regs .FEAT_AA64EL0 = true) (ok : btiFault s = false) :
    __ArmCertEndOfDecode () s = .ok () s := by
  cases h : featureAt s.regs .FEAT_BTI
  · exact eod_off s h
  · rw [eod_on_btc s h nrw aa, btc_run s h nrw aa, ok]
    rfl

/-- In the absence of a branch-target fault, only a classified retry program
can contribute data. The undefined and reserved-hint tails preserve events. -/
public theorem retryDecode_noDataV3 {real : Type} [SailReal real]
    {inv : InventoryWitnesses} {r : State} {w : BitVec 32}
    (out : SeeRetryCertF.RetryOutcome real inv w r) (ok : btiFault r = false)
    (prog : ∀ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      classifyAbove inv (Register.SEE.get r.regs) w = some d →
      cs ∈ d.witness.spec.cases → cs.ctx.Holds r.regs → UserReady d.form r →
      let t := resultState ((cs.prog real d.fields).run r)
      EventsPrefix r t ∧ NoSveData r t ∧ dataVATraceV3 (eventDelta r t) = []) :
    let t := resultState ((__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r)
    EventsPrefix r t ∧ NoSveData r t ∧ dataVATraceV3 (eventDelta r t) = [] := by
  dsimp only
  rcases out with ⟨d, cs, cl, hc, ctx, ready, _, _, _, eq, _⟩ |
      ⟨_, _, ready, _, eq⟩ | ⟨_, _, _, ready, _, eq⟩
  · rw [eq]
    exact prog d cs cl hc ctx ready
  · have u := ((cycleExecReady_iff r).1 ready).1.user
    rw [eq]
    apply noDataV3_of_events_eq
    simp only [Bind.bind, EStateM.bind, decode_end r u.aarch64 u.aa64el0 ok]
    rfl
  · have u := ((cycleExecReady_iff r).1 ready).1.user
    let q := BtiStep.bumpsState [4018] { r with regs := Register.SEE.set 104 r.regs }
    have hd := decode_end q u.aarch64 u.aa64el0 ok
    rw [eq]
    apply noDataV3_of_events_eq
    simp only [EStateM.bind, hd, q]
    rfl

end IsaWitness.Std.Cycle.Proof
