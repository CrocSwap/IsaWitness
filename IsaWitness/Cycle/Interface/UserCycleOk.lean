/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserCycle

@[expose] public noncomputable section

set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- A call of kind `k` on the cycle's own paths, within the S3 call scope `S` (the per-call
argument premise `S3RunScope` gives at every call site, e.g. `fpAccessTrap el` only with
`el ∈ {1, 2}`: reviewer-2 HIGH-1) and from a call-site state meeting `P`: a normal return changes
registers only within `ws`; an error result is never SEE, and an `ExceptionTaken` result is not at
EL0 unless it too changes registers only within `ws` (a halting debug event ends in
`ExceptionTaken` at EL0, writing EDSCR/DLR/DSPSR). A non-`User` error (an
assertion) cannot occur inside an `InstrCycle` (`__TopLevel` returns `.ok`), so it is left
unconstrained. `P` is the prover's call-site precondition (e.g. debug counts chosen, no
transaction): it rules out lazy initialisations on `.ok` paths (the debug-count draws
`if NUM_WATCHPOINTS == -1 then writeReg …`) and transactional aborts (reviewer-2). -/
def CallOkUnder (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop) (k : CallKind)
    (ws : List Loc) : Prop :=
  ∀ {α : Type} (c : Call α), c.kind = k → ∀ s : State, S s c → P s →
    (∀ v s', (c.run : SailM α) s = .ok v s' →
      ∀ l : Loc, (∀ x ∈ ws, x.overlaps l = false) → Agree [l] s.regs s'.regs) ∧
    (∀ e s', (c.run : SailM α) s = .error e s' →
      (e = .User (.Error_ExceptionTaken ()) → s'.regs.PSTATE.EL ≠ 0#2 ∨
        ∀ l : Loc, (∀ x ∈ ws, x.overlaps l = false) → Agree [l] s.regs s'.regs) ∧
      ∀ x, e = .User x → IsSEE x = false)

/-- Exception-shaped kinds: `CallOkUnder S P k []` (a normal return keeps every
register). -/
abbrev ExcCallOk (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop) (k : CallKind) :
    Prop :=
  CallOkUnder S P k []

/-- `FormAvoids` with per-call frames (option 1), or frames on the cycle's own paths under the
call-site precondition `P` (option 2b; exception-shaped and memory kinds). -/
def FormAvoidsOk (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (inv : InventoryWitnesses) (ls : List Loc) (w : BitVec 32) : Prop :=
  ∀ d : DecodedForm inv, (classify inv w = some d ∨ ∃ see, classifyAbove inv see w = some d) →
    (∀ x ∈ d.witness.effects.writes, ∀ l ∈ ls, x.overlaps l = false) ∧
    ∀ k ∈ d.witness.effects.calls,
      ∃ ws, (CallFrames k ws ∨ CallOkUnder S P k ws) ∧ ∀ x ∈ ws, ∀ l ∈ ls, x.overlaps l = false

/-- The S3 call scope `S` on the SEE-retry first pass: `S3RunScope` covers the executing program
only; the first-pass program of `classify`'s form, which raises SEE, also meets `S` at every call
during the retry. -/
def S3RetryScope (real : Type) [SailReal real] (S : ∀ {α : Type}, State → Call α → Prop)
    (inv : InventoryWitnesses) (s : State) : Prop :=
  ∀ sF sX drawn w (d0 : DecodedForm inv) (c0 : Case d0.witness.spec.Fields),
    ReachExec s sF sX drawn w → classify inv w = some d0 → c0 ∈ d0.witness.spec.cases →
    c0.ctx.Holds sX.regs → (c0.prog real d0.fields).CallArgs S (fun _ => True)

/-- `P` is determined by the register locations `ls`: states agreeing on `ls` agree on `P`. The P5
export proves it for its `P` with `ls = cfgLocs`. -/
def PDetermined (P : State → Prop) (ls : List Loc) : Prop :=
  ∀ s s' : State, Agree ls s.regs s'.regs → P s → P s'

end IsaWitness.Std.Cycle
