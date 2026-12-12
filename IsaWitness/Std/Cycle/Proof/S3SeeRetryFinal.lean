module
public import IsaWitness.Std.Cycle.Proof.S3CallNoSeeProof
public import IsaWitness.Std.Cycle.Proof.S3SeeCleanTable
public import IsaWitness.Std.Cycle.Proof.S3CallNoSee
import all IsaWitness.Std.Cycle.Proof.S3SeeRetry

/-!
# Gap 1c `seeRetryInv`, discharged up to the decision 134/139 residual

A shadowing form that raises `Error_See` from `sX` to `sExec` preserves `ExecInv` and modifies only `Register.SEE`,
for any inventory whose witnesses are `fullInventory`'s. Ingredients:
* per-program `SeeClean` (`S3SeeCleanTable.seeClean_fullInventory`);
* per-program `DrawsSafe` (the census's `drawsSafe_inventory`, passed in);
* `PrimNoSee` from the proven call roots and the named residual `ModelCallsNoSee` (`S3CallNoSee`);
* the heavy forms' raise kinds, proved (`S3SeeRaises`, `S3HeavyVecFix`; decisions 144, 214).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.CallNoSee IsaWitness.Std.Cycle.Proof.S3SeeCleanTable
namespace IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
set_option autoImplicit false

public section

/-- **Gap 1c (`seeRetryInv`)** for an inventory linked to `fullInventory`, given its draw safety and the
proved `ModelCallsNoSee` (decision 235, `S3CallNoSeeProof`); the heavy forms' raise kinds are proved
(decision 214). -/
theorem seeRetryInv_of_link {inv : InventoryWitnesses}
    (link : ∀ (f : Form) (w : FormWitness f), inv f = some w → fullInventory f = some w)
    (hDraws : ∀ (f : Form) (w : FormWitness f), inv f = some w →
      ∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈ w.spec.cases →
        ∀ fields, (cs.prog real fields).DrawsSafe)
    {real : Type} [SailReal real] [SailReal.Laws real]
    {w : BitVec 32} {sX sExec : IsaWitness.Std.State} {d0 : DecodedForm inv}
    {c0 : Case d0.witness.spec.Fields} {e : exception}
    (_hcl : classify inv w = some d0) (hc0 : c0 ∈ d0.witness.spec.cases) (_hctx : c0.ctx.Holds sX.regs)
    (hrun : (c0.prog real d0.fields).run sX = .error (.User e) sExec) (hsee : IsSEE e = true)
    (hEI : ExecInv sX sX) : ExecInvW [.bInt .SEE] sX sExec :=
  (seeClean_fullInventory d0.form d0.witness (link _ _ d0.inInv) real c0 hc0 d0.fields).execInvW
    (primNoSee_of CallNoSee.modelCallsNoSee) (hDraws d0.form d0.witness d0.inInv real c0 hc0 d0.fields)
    ⟨hEI, Exception.restore_self _ _⟩ hrun hsee

end
end IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
