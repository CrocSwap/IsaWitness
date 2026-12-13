module
public import IsaWitness.ModelIface.Core.Interface.Laws
public import ArmFull
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.Roots ([F], D542/D578)

The shapes consumers use to state facts about model roots. F holds NO per-root table:
* A consumer states its theorem under hypotheses `(hX : ∀ args, RespectsSig σX (X args))` and mask
conditions
  on `σX` (for example `σX.wmask &&& M = 0`). It never needs the literal value of `σX`.
* Release instantiates `σX` with the generated literal and discharges `hX` with the [X] export
  (`IsaWitness.ModelIface.Export`, generated, one theorem per root consumers name). It discharges
  the mask conditions by `decide` over literals.
So a new consumer root is a new export theorem, not an F amendment (burn-5 review, item 4).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.ModelIface
set_option autoImplicit false

variable {real : Type} [Sail.SailReal real]

/-- A root summary as consumers see it: masks and flags only. -/
structure RootSig where
  wmask : Nat
  rmask : Nat
  elChange : Bool
  raises : List RaiseKind
  calls : List CallKind
  mayFail : Bool

/-- A full summary refines a root signature when the masks and flags coincide. -/
def FnSummary.Refines (σ : FnSummary) (r : RootSig) : Prop :=
  σ.WF ∧ σ.wmask = r.wmask ∧ σ.rmask = r.rmask ∧ σ.elChange = r.elChange ∧ σ.raises = r.raises ∧
    σ.calls = r.calls ∧ σ.mayFail = r.mayFail

/-- `m` respects some well-formed summary with signature `r`, unary and relational. -/
def RespectsSig {α : Type} (r : RootSig) (m : SailM α) : Prop :=
  ∃ σ : FnSummary, σ.Refines r ∧ Respects σ m ∧ RespectsRel σ m

/-- Same registers, memory, tags and events (today's `Exception.Drive.Same`). -/
def Same (s t : St) : Prop := t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧
    t.events = s.events

/-- `X` at `s` behaves as some `Y` with property `P`, run at a `Same` state (today's
`Exception.Lead`). -/
def Lead (X : SailM Unit) (s : St) (P : SailM Unit → Prop) : Prop :=
  ∃ (Y : SailM Unit) (s' : St), P Y ∧ Same s s' ∧ X s = Y s'

/-- The EL0 trap path spec of a system-register handler `H` (today's `HandlerTraps`). The post is
the Lead continuation that the recorded script's last step (`trap_at`) proves, with the syndrome
kept (C1 consumers use it). `guard`, `target` and `iss` are generated literals per script class (39
of 42 handlers share one class). -/
def TrapSpec (H : SailM Unit) (guard : St → Prop) (target : St → BitVec 2) (iss : St →
    BitVec 25) : Prop :=
  ∀ s u : St, Same s u → guard s →
    Lead H u (fun next => ∃ rec : ExceptionRecord,
      rec.exceptype = .Exception_SystemRegisterTrap ∧ rec.syndrome = iss s ∧
      next = AArch64_TakeException (target s) rec s.regs._PC 0)

/-- `MaybeZeroSVEUppers` keeps the low 128 bits of every Z register (the AArch64 V registers):
today's `mz_keeps_v`, a ModelIface fact by D590 (Arch cites it; the proof is private to ModelIface).
-/
def MzKeepsVLaw : Prop :=
  ∀ (el : BitVec 2) (s t : St), MaybeZeroSVEUppers el s = .ok () t →
    ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128

end IsaWitness.ModelIface
