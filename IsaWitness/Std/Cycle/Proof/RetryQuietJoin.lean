module
public import IsaWitness.Std.Cycle.Proof.RetryDecodeV3
public import IsaWitness.Std.Cycle.Proof.RetryNoDataV3
public import IsaWitness.Std.Cycle.Proof.EntryNoDataV3
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public theorem retryPath_noDataV3 {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3Hyp inv s c acc) (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (wr : WitnessedRetry inv s c acc) {f x r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (reach : ReachExec s f x drawn w) {d : DecodedForm inv} (hd : classify inv w = some d)
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases) (ctx : cs.ctx.Holds x.regs)
    {e : exception} (hrun : (cs.prog real d.fields).run x = .error (.User e) r) (see : IsSEE e = true)
    (ok : btiFault r = false)
    (prog : ∀ (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      classifyAbove inv (Register.SEE.get r.regs) w = some d →
      cs ∈ d.witness.spec.cases → cs.ctx.Holds r.regs → UserReady d.form r →
      let t := resultState ((cs.prog real d.fields).run r)
      EventsPrefix r t ∧ NoSveData r t ∧ dataVATraceV3 (eventDelta r t) = []) :
    let t := resultState ((__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r)
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨pre, out⟩ := retry_noDataV3 H host wr reach hd hc ctx hrun see
  exact noDataV3_trans pre (retryDecode_noDataV3 out ok prog)

end IsaWitness.Std.Cycle.Proof
