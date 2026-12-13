module
public import IsaWitness.ModelIface.Core.Interface.Vocab
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.S1 ([F], D578, D617)

The vocabulary that the signed statement S1 (`s1-summary`) and the ModelFacts statements name, under
their v10 namespaces so that the signed text stays verbatim: `Kit.Closure` (`St`, `M`, `Closed`),
`Kit.Closure.CS` (`ClosedCS`, `fin`, `CsKeep`), `Kit.Closure.RL.ClosedRL`, `Kit.Closure.WKeep`
(`W`, `mapFin`, `sameRegs`, `WKeep`), `Kit.Closure.UserOnly` (`Allowed`, `Runs`, `UserOnly`,
`ReadBacked`, `SafeME`) and `SummaryPhase0` (the phase-0 summary record and `Respects`). Copied from
the pinned v10 files (PINNED.txt); definitions only (rule C7). The S1 theorems are
`IsaWitness.ModelIface.Export` theorems, proved in P.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false

namespace IsaWitness.Std.Kit.Closure

abbrev St := SequentialState Regs oracleChoiceSource
abbrev M := SailM

/-- A program property closed under `pure`, `bind`, `throw` and the Sail library primitives. -/
structure Closed (P : ∀ {α : Type}, M α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), P (pure a : M α)
  bind : ∀ {α β : Type} (p : M α) (f : α → M β), P p → (∀ a, P (f a)) → P (p >>= f)
  throw : ∀ {α : Type} (e : Sail.Error ArmFull.exception), P (EStateM.throw e : M α)
  readReg : ∀ {α : Type} (r : RegisterRef ArmFull.Regs α), P (readReg r : M α)
  logEvent : ∀ (e : Sail.ConcurrencyInterfaceV1.Event),
    P (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit)
  occLabel : ∀ (n : Nat), P (occLabel n : M ChoiceLabel)
  chooseAt : ∀ (q : Sail.Primitive) (l : ChoiceLabel),
    P (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect)
  choose : ∀ (q : Sail.Primitive), P (Sail.ConcurrencyInterfaceV1.PreSail.choose q : M q.reflect)
  memRead : ∀ {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    P (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _)
  writeByte : ∀ (a : Nat) (v : BitVec 8),
    P (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit)
  /-- exception handling (`sailTryCatch`: the instruction-level handler of
  `ExecuteA64`/`ExecuteA32`/`ExecuteT32`) -/
  tryCatch : ∀ {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α), P p → (∀ e, P (h e)) →
    P (EStateM.tryCatch p h : M α)

end IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.Kit.Closure.CS
open IsaWitness.Std.Kit.Closure (St M)

/-- A program property closed under `pure`, `bind`, `throw` and the Sail library primitives other
than the anonymous `choose`. -/
structure ClosedCS (P : ∀ {α : Type}, M α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), P (pure a : M α)
  bind : ∀ {α β : Type} (p : M α) (f : α → M β), P p → (∀ a, P (f a)) → P (p >>= f)
  throw : ∀ {α : Type} (e : Sail.Error ArmFull.exception), P (EStateM.throw e : M α)
  readReg : ∀ {α : Type} (r : RegisterRef ArmFull.Regs α), P (readReg r : M α)
  logEvent : ∀ (e : Sail.ConcurrencyInterfaceV1.Event),
    P (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit)
  occLabel : ∀ (n : Nat), P (occLabel n : M ChoiceLabel)
  chooseAt : ∀ (q : Sail.Primitive) (l : ChoiceLabel),
    P (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect)
  memRead : ∀ {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    P (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _)
  writeByte : ∀ (a : Nat) (v : BitVec 8),
    P (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit)
  /-- exception handling (`sailTryCatch`: the instruction-level handler of
  `ExecuteA64`/`ExecuteA32`/`ExecuteT32`) -/
  tryCatch : ∀ {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α), P p → (∀ e, P (h e)) →
    P (EStateM.tryCatch p h : M α)

/-- The final state of a run, on success or error. -/
def fin {ε α : Type} : EStateM.Result ε St α → St
  | .ok _ s => s
  | .error _ s => s

/-- Every run keeps `choiceState`. Irreducible, so a failed rule attempt never evaluates the
program. -/
@[irreducible] def CsKeep {α : Type} (p : M α) : Prop :=
  ∀ s : St, (fin (p s)).choiceState = s.choiceState

end IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.Kit.Closure (St M)

/-- A program property closed under `pure`, `bind`, `throw` and the Sail library primitives. -/
structure ClosedRL (sameRegs : Regs → Regs → Prop) (P : ∀ {α : Type}, M α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), P (pure a : M α)
  bind : ∀ {α β : Type} (p : M α) (f : α → M β), P p → (∀ a, P (f a)) → P (p >>= f)
  throw : ∀ {α : Type} (e : Sail.Error ArmFull.exception), P (EStateM.throw e : M α)
  readReg : ∀ {α : Type} (r : RegisterRef ArmFull.Regs α),
    (∀ a b, sameRegs a b → r.get a = r.get b) →
    P (readReg r : M α)
  logEvent : ∀ (e : Sail.ConcurrencyInterfaceV1.Event),
    P (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit)
  occLabel : ∀ (n : Nat), P (occLabel n : M ChoiceLabel)
  chooseAt : ∀ (q : Sail.Primitive) (l : ChoiceLabel),
    P (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect)
  choose : ∀ (q : Sail.Primitive), P (Sail.ConcurrencyInterfaceV1.PreSail.choose q : M q.reflect)
  writeByte : ∀ (a : Nat) (v : BitVec 8),
    P (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit)
  /-- exception handling (`sailTryCatch`: the instruction-level handler of
  `ExecuteA64`/`ExecuteA32`/`ExecuteT32`) -/
  tryCatch : ∀ {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α), P p → (∀ e, P (h e)) →
    P (EStateM.tryCatch p h : M α)

end IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.Closure (St M)

/-- The state after writing `v` to `R`. -/
def W {τ : Type} (R : RegisterRef Regs τ) (v : τ) (s : St) : St := { s with regs := R.set v s.regs }

/-- Apply a state map to the final state of a result. -/
def mapFin {ε α : Type} (f : St → St) : EStateM.Result ε St α → EStateM.Result ε St α
  | .ok a t => .ok a (f t)
  | .error e t => .error e (f t)

/-- `p` commutes with every write to `R`. Irreducible, so a failed rule attempt never evaluates the
program. -/
@[irreducible] def WKeep {τ : Type} (R : RegisterRef Regs τ) {α : Type} (p : M α) : Prop :=
  ∀ (v : τ) (s : St), p (W R v s) = mapFin (W R v) (p s)

/-- Register files related by one write to `R`. -/
def sameRegs {τ : Type} (R : RegisterRef Regs τ) (a b : Regs) : Prop := ∃ v, b = R.set v a

end IsaWitness.Std.Kit.Closure.WKeep

namespace IsaWitness.Std.Kit.Closure.UserOnly
open IsaWitness.Std.Kit.Closure (St M)

/-- A result either satisfies the normal postcondition or raises an allowed architectural exception.
-/
def Allowed {α : Type} (normal : α → St → Prop) (exceptional : exception → St → Prop) :
    EStateM.Result (Sail.Error exception) St α → Prop
  | .ok value state => normal value state
  | .error (.User reason) state => exceptional reason state
  | .error _ _ => False

/-- A checked contract for a Sail action at the states satisfying its entry predicate. -/
def Runs {α : Type} (start : St → Prop) (normal : α → St → Prop)
    (exceptional : exception → St → Prop) (action : SailM α) : Prop :=
  ∀ state, start state → Allowed normal exceptional (action state)

/-- The action can only finish normally or raise a modelled architectural exception. -/
@[irreducible] def UserOnly {α : Type} (action : SailM α) : Prop :=
  Runs (fun _ => True) (fun _ _ => True) (fun _ _ => True) action

/-- Every byte read is backed by the memory actually used by this action. -/
def ReadBacked (size address : Nat) (state : St) : Prop :=
  ∀ i, i < size → ∃ byte, state.mem.get? (address + i) = some byte

/-- Public here (private in the pinned v10 file): `SafeME`'s exposed body names it. -/
def safeEarlyResult {ε α : Type} : Except (Sail.Error exception ⊕ ε) α → St → Prop
  | .error (.inl (.User _)), _ => True
  | .error (.inl _), _ => False
  | _, _ => True

/-- A Sail early-return block may carry an error in `ExceptT`'s value. A lifted model error is
excluded before the block is lowered, as well as a direct model error from its state monad. -/
def SafeME {ε α : Type} (action : SailME ε α) : Prop :=
  Runs (fun _ => True) safeEarlyResult (fun _ _ => True) (ExceptT.run action)

end IsaWitness.Std.Kit.Closure.UserOnly

namespace IsaWitness.Std.SummaryPhase0
open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (St M)
/-- An over-approximate effect summary of a model program.
* `writes`: the register-write footprint, in canonical locations. Every location that overlaps
  none of them keeps its value on every result, whether normal or error.
* `elChange`: if `false`, `PSTATE.EL` is unchanged on every result. It is implied by `writes`
  (`elChange_of_writes`) and kept as a cached flag for the cycle statement S3.
* `raises`: the kinds of architectural exception (`Sail.Error.User`) the program may end in.
* `calls`: the memory-effect kinds. If no memory-write kind is listed, `mem` and `tags` are
unchanged.
* `mayFail`: if `false`, no result is a model-internal error (`Sail.Error` other than `User`). This
covers
  halt, assert, unreachable and fuel exhaustion. -/
structure Summary where
  writes : List Loc
  elChange : Bool
  raises : List RaiseKind
  calls : List CallKind
  mayFail : Bool

/-- The call kinds that may change `mem` or `tags` (the memory-write constructors of `CallKind`). -/
def memWriteKinds : List CallKind :=
  [.write, .writeP, .writePO, .atomic, .atomicRCW, .tagWrite, .store64B, .store64BRet, .gcsPush]

/-- The empty summary: no writes, no EL change, no raises, no memory writes, no model error. -/
def Summary.bot : Summary := ⟨[], false, [], [], false⟩

/-- Summary order: every effect allowed by `σ` is allowed by `τ`. Decidable (bounded quantifiers
over lists with decidable equality), so the generator closes it with `decide`. -/
def Summary.Le (σ τ : Summary) : Prop :=
  (∀ l ∈ σ.writes, l ∈ τ.writes) ∧ (σ.elChange = true → τ.elChange = true) ∧
  (∀ k ∈ σ.raises, k ∈ τ.raises) ∧ (∀ c ∈ σ.calls, c ∈ τ.calls) ∧ (σ.mayFail = true →
      τ.mayFail = true)

/-- The join for branches and sequencing (list union by append; duplicates are harmless). -/
def Summary.join (σ τ : Summary) : Summary :=
  ⟨σ.writes ++ τ.writes, σ.elChange || τ.elChange, σ.raises ++ τ.raises, σ.calls ++ τ.calls,
    σ.mayFail || τ.mayFail⟩

/-- `l` overlaps none of `ws`. -/
def Outside (ws : List Loc) (l : Loc) : Prop := ∀ w ∈ ws, w.overlaps l = false

/-- One result `r` of a run from `s` stays within `σ`. -/
def RespectsResult {α : Type} (σ : Summary) (s : St)
    (r : EStateM.Result (Sail.Error ArmFull.exception) St α) : Prop :=
  (∀ l, Outside σ.writes l → Agree [l] s.regs (resultState r).regs) ∧
  (σ.elChange = false → (resultState r).regs.PSTATE.EL = s.regs.PSTATE.EL) ∧
  (∀ (e : ArmFull.exception) (s' : St), r = .error (.User e) s' → RaiseKind.of e ∈ σ.raises) ∧
  (σ.mayFail = false → ∀ (e : Sail.Error ArmFull.exception) (s' : St), r = .error e s' → ∃ u,
      e = .User u) ∧
  ((∀ k ∈ memWriteKinds, k ∉ σ.calls) → (resultState r).mem = s.mem ∧ (resultState r).tags = s.tags)

/-- The raw model program `m` stays within `σ` from every state. This is the
`Prog.Writes/Calls/Raises` vocabulary lifted from spec programs to model functions. -/
def Respects {α : Type} (m : M α) (σ : Summary) : Prop := ∀ s : St, RespectsResult σ s (m s)

/-- `Respects` from the states meeting `pre` only. This is the form S3(c) uses ("no model error
under `UserReadyCycle`"), where `mayFail = false` holds only under a precondition. It is NOT closed
under `bind` without a mid-condition. Its composition goes through the existing
`Kit/Closure/UserOnly` contracts (`Runs start normal exceptional`), not through the generator. -/
def RespectsOn {α : Type} (pre : St → Prop) (m : M α) (σ : Summary) : Prop :=
  ∀ s : St, pre s → RespectsResult σ s (m s)

/-- `Respects` as a program property, in the shape `ClosedCS` and `prop_stmt%` take. -/
def RespectsP (σ : Summary) {α : Type} (m : M α) : Prop := Respects m σ


end IsaWitness.Std.SummaryPhase0
