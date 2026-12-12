module
public import Sail.Attr
public import Sail.Common

public import Std.Data.ExtDHashMap
public import Std.Data.ExtHashMap public meta import ArmCert.BuildTools.ExposedRepr public meta import ArmCert.BuildTools.ExposedHashable set_option backward.proofsInPublic true @[expose] public section

namespace Sail.ConcurrencyInterfaceV1

/-- Static label of a nondeterministic choice (an `undefined_*` / `internal_pick` call site).
The Sail-to-Lean backend emits one label per call site, so a labelled draw reads the oracle
without advancing any state: two control-flow paths that perform different draws still end in
the same state, which lets a specializer merge them.
* `site n`    : call site `n`, statically checked to execute at most once per top-level call.
* `occ n k`   : `k`-th dynamic execution of call site `n` (sites that may execute repeatedly:
                inside loops, recursive functions, or helpers invoked more than once).
* `child ℓ i` : `i`-th draw inside a generated `undefined_<T>` initialiser called with label `ℓ`.
* `anon k`    : `k`-th unlabelled draw (legacy `choose`; hand-written code only). -/
inductive ChoiceLabel where
  | site (n : Nat)
  | occ (n k : Nat)
  | child (parent : ChoiceLabel) (i : Nat)
  | anon (k : Nat)
  deriving DecidableEq, Hashable, Repr, Inhabited

structure ChoiceSource where
  (α : Type)
  (nextState : Sail.Primitive → α → α)
  (choose : ∀ p : Sail.Primitive, α → p.reflect)
  /-- Labelled draw: the value chosen at label `ℓ`; does not change the choice state. -/
  (chooseAt : ∀ p : Sail.Primitive, ChoiceLabel → α → p.reflect)

/-- An arbitrary oracle: one value for every (label, primitive type). -/
abbrev Oracle := ChoiceLabel → (p : Sail.Primitive) → p.reflect

/-- The universal choice source. Its state is an arbitrary oracle (plus the counter of legacy
unlabelled draws), so a statement quantified over the machine state is quantified over every
resolution of every nondeterministic choice. Generated models use this source; nothing fixes a
choice to a constant. -/
def oracleChoiceSource : ChoiceSource where
  α := Oracle × Nat
  nextState _ s := (s.1, s.2 + 1)
  choose p s := s.1 (.anon s.2) p
  chooseAt p ℓ s := s.1 ℓ p

def trivialChoiceSource : ChoiceSource where
  α := Unit
  nextState _ _ := ()
  choose p _ :=
    match p with
    | .bool => false
    | .bit => 0
    | .int => 0
    | .nat => 0
    | .string => ""
    | .fin _ => 0
    | .bitvector _ => 0
  chooseAt p _ _ :=
    match p with
    | .bool => false
    | .bit => 0
    | .int => 0
    | .nat => 0
    | .string => ""
    | .fin _ => 0
    | .bitvector _ => 0

class Arch where
  va_size : Nat
  pa : Type
  arch_ak : Type
  translation : Type
  trans_start : Type
  trans_end : Type
  abort : Type
  barrier : Type
  cache_op : Type
  tlb_op : Type
  fault : Type
  sys_reg_id : Type

inductive Access_variety where
  | AV_plain
  | AV_exclusive
  | AV_atomic_rmw
  deriving Inhabited, DecidableEq, Repr

export Access_variety (AV_plain AV_exclusive AV_atomic_rmw)

inductive Access_strength where
  | AS_normal
  | AS_rel_or_acq
  | AS_acq_rcpc
  deriving Inhabited, DecidableEq, Repr

export Access_strength(AS_normal AS_rel_or_acq AS_acq_rcpc)

structure Explicit_access_kind where
  variety : Access_variety
  strength : Access_strength
deriving Repr

inductive Access_kind (arch : Type) where
  | AK_explicit (_ : Explicit_access_kind)
  | AK_ifetch (_ : Unit)
  | AK_ttw (_ : Unit)
  | AK_arch (_ : arch)
  deriving Inhabited, Repr

export Access_kind(AK_explicit AK_ifetch AK_ttw AK_arch)


structure Mem_read_request
  (n : Nat) (vasize : Nat) (pa : Type) (ts : Type) (arch_ak : Type) where
  access_kind : Access_kind arch_ak
  va : (Option (BitVec vasize))
  pa : pa
  translation : ts
  size : Int
  tag : Bool
  deriving Inhabited, Repr

structure Mem_write_request
  (n : Nat) (vasize : Nat) (pa : Type) (ts : Type) (arch_ak : Type) where
  access_kind : Access_kind arch_ak
  va : (Option (BitVec vasize))
  pa : pa
  translation : ts
  size : Int
  value : (Option (BitVec (8 * n)))
  tag : (Option Bool)
  deriving Inhabited, Repr

/-- The trivial architecture (every parameter `Unit`), for models without `instantiation`s. -/
def Arch.trivial : Arch where
  va_size := 64
  pa := Unit
  arch_ak := Unit
  translation := Unit
  trans_start := Unit
  trans_end := Unit
  abort := Unit
  barrier := Unit
  cache_op := Unit
  tlb_op := Unit
  fault := Unit
  sys_reg_id := Unit

/-- Fork (H3, effects as events): an architectural side effect of the sequential model, appended to
`SequentialState.events` in program order. Payloads are the model's own `Arch` types, so for Arm a
barrier event carries the full `Barrier` value (`Barrier_DMB`/`Barrier_DSB` with domain, types and
nXS, `Barrier_ISB`, `Barrier_SSBB`, `Barrier_PSSBB`, `Barrier_SB`, and any constructor a splice adds,
e.g. CSDB). Memory events record the physical address, the size in bytes, the virtual address (if
any), the access kind and the tag request; a write also records the value written. A memory event is
logged when the request is issued, before the access, so a faulting access still leaves its event. -/
inductive Event [Arch] where
  | barrier (b : Arch.barrier)
  /-- Fork (integration): a barrier with no constructor in the model's (non-scattered) barrier union,
  added by a splice through its own extension union (Arm: `BarrierExt.Barrier_CSDB`); carries the
  constructor's `repr`, so it stays distinct from every `Arch.barrier` value. -/
  | barrierExt (desc : String)
  | cacheOp (op : Arch.cache_op)
  | tlbi (op : Arch.tlb_op)
  | translationStart (ts : Arch.trans_start)
  | translationEnd (te : Arch.trans_end)
  | takeException (f : Arch.fault)
  | returnException (pa : Arch.pa)
  | memRead (pa : Nat) (size : Nat) (va : Option Nat) (kind : Access_kind Arch.arch_ak) (tag : Bool)
  | memWrite (pa : Nat) (size : Nat) (va : Option Nat) (kind : Access_kind Arch.arch_ak)
      (value : Option (BitVec (8 * size))) (tag : Option Bool)

end Sail.ConcurrencyInterfaceV1

namespace Sail.ConcurrencyInterfaceV1

open Sail (Result)

variable {Regs : Type}

section
-- Fork (H3): scoped so that `[Arch]` is not auto-included in theorems that do not need it.
variable [Arch]

/-- Fork (structured registers): `Regs` is the model's generated register-file structure
(banks of same-typed registers as total maps `RegMap`, plus named fields). Reads are total.
Fork (H3): `events` is the append-only log of architectural side effects (see `Event`). -/
structure SequentialState (Regs : Type) (c : ChoiceSource) [Arch] where
  regs : Regs
  choiceState : c.α
  /-- Per-site occurrence counters for labelled sites that may execute more than once. -/
  choiceOcc : Std.ExtHashMap Nat Nat
  mem : Std.ExtHashMap Nat (BitVec 8)
  tags : Unit
  cycleCount : Nat -- Part of the concurrency interface. See `{get_}cycle_count`
  sailOutput : Array String -- TODO: be able to use the IO monad to run
  /-- Fork (H3): side-effect events, oldest first. Nothing in the model reads this field. -/
  events : Array Event

/-- The state with its event log cleared. Proofs that do not care about events compare states up to
`eraseEvents`; appending events never changes it (`eraseEvents_pushEvent`). -/
def SequentialState.eraseEvents (s : SequentialState Regs c) : SequentialState Regs c :=
  { s with events := #[] }

@[simp] theorem SequentialState.eraseEvents_pushEvent (s : SequentialState Regs c) (e : Event) :
    SequentialState.eraseEvents { s with events := s.events.push e } = SequentialState.eraseEvents s := rfl

@[simp] theorem SequentialState.eraseEvents_setEvents (s : SequentialState Regs c) (es : Array Event) :
    SequentialState.eraseEvents { s with events := es } = SequentialState.eraseEvents s := rfl

@[simp] theorem SequentialState.eraseEvents_idem (s : SequentialState Regs c) :
    SequentialState.eraseEvents (SequentialState.eraseEvents s) = SequentialState.eraseEvents s := rfl

/-! Every non-event field of the state is a field of `eraseEvents` (definitionally). -/
@[simp] theorem SequentialState.eraseEvents_regs (s : SequentialState Regs c) : s.eraseEvents.regs = s.regs := rfl
@[simp] theorem SequentialState.eraseEvents_mem (s : SequentialState Regs c) : s.eraseEvents.mem = s.mem := rfl
@[simp] theorem SequentialState.eraseEvents_choiceState (s : SequentialState Regs c) :
    s.eraseEvents.choiceState = s.choiceState := rfl
@[simp] theorem SequentialState.eraseEvents_choiceOcc (s : SequentialState Regs c) :
    s.eraseEvents.choiceOcc = s.choiceOcc := rfl
@[simp] theorem SequentialState.eraseEvents_cycleCount (s : SequentialState Regs c) :
    s.eraseEvents.cycleCount = s.cycleCount := rfl
@[simp] theorem SequentialState.eraseEvents_sailOutput (s : SequentialState Regs c) :
    s.eraseEvents.sailOutput = s.sailOutput := rfl
@[simp] theorem SequentialState.eraseEvents_events (s : SequentialState Regs c) : s.eraseEvents.events = #[] := rfl

/-- Two states agree except for their event logs iff their `eraseEvents` agree. -/
theorem SequentialState.eraseEvents_eq_iff (s t : SequentialState Regs c) :
    s.eraseEvents = t.eraseEvents ↔
      s.regs = t.regs ∧ s.choiceState = t.choiceState ∧ s.choiceOcc = t.choiceOcc ∧ s.mem = t.mem ∧
      s.tags = t.tags ∧ s.cycleCount = t.cycleCount ∧ s.sailOutput = t.sailOutput := by
  cases s; cases t
  simp only [SequentialState.eraseEvents, SequentialState.mk.injEq, and_true]

abbrev PreSailM (Regs : Type) (c : ChoiceSource) (ue: Type) :=
  EStateM (Sail.Error ue) (SequentialState Regs c)

variable (Regs) in
abbrev PreSailME c ue α := ExceptT (Sail.Error ue ⊕ α) (PreSailM Regs c ue)

end

/-- Fork (structured registers): one bank of same-typed registers, a total map from the bank's
key enum. `RegMap.set` is the only update; `set_same`/`set_ne` are the read-after-write lemmas. -/
abbrev RegMap (κ : Type) (α : Type) := κ → α

namespace RegMap
variable {κ α : Type} [DecidableEq κ]
/-- Update one register of a bank. -/
@[inline] def set (f : RegMap κ α) (k : κ) (v : α) : RegMap κ α := fun k' => if k' = k then v else f k'
@[simp] theorem set_same (f : RegMap κ α) (k : κ) (v : α) : set f k v k = v := by simp [set]
@[simp] theorem set_ne (f : RegMap κ α) {k k' : κ} (v : α) (h : k' ≠ k) : set f k v k' = f k' := by
  simp [set, h]
theorem set_apply (f : RegMap κ α) (k : κ) (v : α) (k' : κ) :
    set f k v k' = if k' = k then v else f k' := rfl
@[simp] theorem set_set_same (f : RegMap κ α) (k : κ) (v w : α) : set (set f k v) k w = set f k w := by
  funext k'; simp only [set]; split <;> rfl
end RegMap

/-- Fork (structured registers): a typed register reference is a lens into the register file.
The generated model defines one per register (`Register.<name>`); `get`/`set` are a bank lookup /
`RegMap.set` or a structure field projection / update. -/
structure RegisterRef (Regs : Type) (α : Type) where
  get : Regs → α
  set : α → Regs → Regs

namespace PreSail

variable [Arch]

@[simp_sail]
def sailTryCatch (e : PreSailM Regs c ue α) (h : ue → PreSailM Regs c ue α) :
    PreSailM Regs c ue α :=
  EStateM.tryCatch e fun e =>
    match e with
    | .User u => h u
    | _ => EStateM.throw e

@[simp_sail]
def sailThrow (e : ue) : PreSailM Regs c ue α := EStateM.throw (.User e)

def choose (p : Sail.Primitive) : PreSailM Regs c ue p.reflect :=
  modifyGet
    (fun σ => (c.choose _ σ.choiceState, { σ with choiceState := c.nextState p σ.choiceState }))

/-- Labelled draw: reads the choice at `ℓ`; the state is unchanged (path independent). -/
def chooseAt (p : Sail.Primitive) (ℓ : ChoiceLabel) : PreSailM Regs c ue p.reflect :=
  do pure (c.chooseAt p ℓ (← get).choiceState)

/-- Label of the next dynamic execution of multi-draw site `n` (`occ n k`, `k` counted per site). -/
def occLabel (n : Nat) : PreSailM Regs c ue ChoiceLabel :=
  modifyGet fun σ =>
    let k := σ.choiceOcc.getD n 0
    (.occ n k, { σ with choiceOcc := σ.choiceOcc.insert n (k + 1) })

def undefined_bit_at (ℓ : ChoiceLabel) (_ : Unit) : PreSailM Regs c ue (BitVec 1) :=
  chooseAt .bit ℓ

def undefined_bool_at (ℓ : ChoiceLabel) (_ : Unit) : PreSailM Regs c ue Bool :=
  chooseAt .bool ℓ

def undefined_int_at (ℓ : ChoiceLabel) (_ : Unit) : PreSailM Regs c ue Int :=
  chooseAt .int ℓ

def undefined_nat_at (ℓ : ChoiceLabel) (_ : Unit) : PreSailM Regs c ue Nat :=
  chooseAt .nat ℓ

def undefined_string_at (ℓ : ChoiceLabel) (_ : Unit) : PreSailM Regs c ue String :=
  chooseAt .string ℓ

def undefined_bitvector_at (ℓ : ChoiceLabel) (n : Nat) : PreSailM Regs c ue (BitVec n) :=
  chooseAt (.bitvector n) ℓ

/-- Any value of the inclusive range `[low, high]` (Sail `range('n, 'm)`); empty range is unreachable. -/
def undefined_range_at (ℓ : ChoiceLabel) (low high : Int) : PreSailM Regs c ue Int :=
  if low ≤ high then do
    let i ← chooseAt (.fin (high - low).toNat) ℓ
    pure (low + i.val)
  else throw .Unreachable

def internal_pick_at {α : Type} (ℓ : ChoiceLabel) : List α → PreSailM Regs c ue α
  | [] => throw .Unreachable
  | (a :: as) => do
    let idx ← chooseAt (.fin as.length) ℓ
    pure <| (a :: as).get idx

def undefined_unit (_ : Unit) : PreSailM Regs c ue Unit := pure ()

def undefined_bit (_ : Unit) : PreSailM Regs c ue (BitVec 1) :=
  choose .bit

def undefined_bool (_ : Unit) : PreSailM Regs c ue Bool :=
  choose .bool

def undefined_int (_ : Unit) : PreSailM Regs c ue Int :=
  choose .int

def undefined_range (low high : Int) : PreSailM Regs c ue Int := do
  pure (low + (← choose .int) % (high - low))

def undefined_nat (_ : Unit) : PreSailM Regs c ue Nat :=
  choose .nat

def undefined_string (_ : Unit) : PreSailM Regs c ue String :=
  choose .string

def undefined_bitvector (n : Nat) : PreSailM Regs c ue (BitVec n) :=
  choose <| .bitvector n

def undefined_vector (n : Nat) (a : α) : PreSailM Regs c ue (Vector α n) :=
  pure <| .replicate n a

def internal_pick {α : Type} : List α → PreSailM Regs c ue α
  | [] => .error .Unreachable
  | (a :: as) => do
    let idx ← choose <| .fin (as.length)
    pure <| (a :: as).get idx

@[simp_sail]
def writeReg (r : RegisterRef Regs α) (v : α) : PreSailM Regs c ue PUnit :=
  modify fun s => { s with regs := r.set v s.regs }

/-- Total: every register always has a value (the structured register file has no missing keys). -/
@[simp_sail]
def readReg (r : RegisterRef Regs α) : PreSailM Regs c ue α := do
  pure (r.get (← get).regs)

@[simp_sail]
def readRegRef (reg_ref : RegisterRef Regs α) : PreSailM Regs c ue α :=
  readReg reg_ref

@[simp_sail]
def writeRegRef (reg_ref : RegisterRef Regs α) (a : α) :
  PreSailM Regs c ue Unit :=
  writeReg reg_ref a

@[simp_sail]
def reg_deref (reg_ref : RegisterRef Regs α) : PreSailM Regs c ue α :=
  readRegRef reg_ref

/-- State-passing evaluation of register accesses (used by specializers). -/
theorem readReg_apply (r : RegisterRef Regs α) (s : SequentialState Regs c) :
    (readReg r : PreSailM Regs c ue α) s = .ok (r.get s.regs) s := rfl
theorem writeReg_apply (r : RegisterRef Regs α) (v : α) (s : SequentialState Regs c) :
    (writeReg r v : PreSailM Regs c ue PUnit) s = .ok ⟨⟩ { s with regs := r.set v s.regs } := rfl

@[simp_sail]
def assert (p : Bool) (s : String) : PreSailM Regs c ue Unit :=
  if p then pure () else throw (.Assertion s)

@[simp_sail]
def writeByte (addr : Nat) (value : BitVec 8) : PreSailM Regs c ue PUnit := do
  modify fun s => { s with mem := s.mem.insert addr value }

@[simp_sail]
def writeBytes (addr : Nat) (value : BitVec (8 * n)) : PreSailM Regs c ue Bool := do
  let list := List.ofFn (λ i : Fin n => (addr + i.val, value.extractLsb' (8 * i.val) 8))
  List.forM list (λ (a, v) => writeByte a v)
  pure true

@[simp_sail]
def writeByteVec (addr : Nat) (value : Vector (BitVec 8) n) : PreSailM Regs c ue Bool := do
  let list := List.ofFn (λ i : Fin n => (addr + i.val, value[i]))
  List.forM list (λ (a, v) => writeByte a v)
  pure true

@[simp_sail]
def write_ram (addr_size data_size : Nat) (_hex_ram addr : BitVec addr_size) (value : BitVec (8 * data_size)) :
    PreSailM Regs c ue Unit := do
  let _ ← writeBytes addr.toNat value
  pure ()

@[simp_sail]
def readByte (addr : Nat) : PreSailM Regs c ue (BitVec 8) := do
  let .some s := (← get).mem.get? addr
    | throw (.OutOfMemoryRange addr)
  pure s

@[simp_sail]
def readBytes (size : Nat) (addr : Nat) : PreSailM Regs c ue ((BitVec (8 * size)) × Option Bool) :=
  match size with
  | 0 => pure (default, none)
  | 1 => do
    let b ← readByte addr
    have h : 8 * 1 = 8 := rfl
    return (h ▸ b, none)
  | n + 1 => do
    let b ← readByte addr
    let (bytes, bool) ← readBytes n (addr+1)
    have h : 8 * n + 8 = 8 * (n + 1) := by omega
    return (h ▸ bytes.append b, bool)

/-- Byte reads never change the state (in particular they log no event). -/
theorem readByte_state (addr : Nat) (s : SequentialState Regs c) :
    (∃ v, (readByte addr : PreSailM Regs c ue _) s = .ok v s) ∨
    (∃ e, (readByte addr : PreSailM Regs c ue _) s = .error e s) := by
  unfold readByte
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases s.mem.get? addr with
  | some b => exact .inl ⟨b, rfl⟩
  | none => exact .inr ⟨_, rfl⟩

theorem readBytes_state (n addr : Nat) (s : SequentialState Regs c) :
    (∃ v, (readBytes n addr : PreSailM Regs c ue _) s = .ok v s) ∨
    (∃ e, (readBytes n addr : PreSailM Regs c ue _) s = .error e s) := by
  induction n generalizing addr with
  | zero => exact .inl ⟨_, rfl⟩
  | succ n ih =>
    rcases n with _ | n
    · unfold readBytes
      simp only [bind, EStateM.bind]
      rcases readByte_state (ue := ue) addr s with ⟨v, h⟩ | ⟨e, h⟩ <;> rw [h]
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    · unfold readBytes
      simp only [bind, EStateM.bind]
      rcases readByte_state (ue := ue) addr s with ⟨v, h⟩ | ⟨e, h⟩ <;> rw [h]
      · rcases ih (addr + 1) with ⟨w, h'⟩ | ⟨e', h'⟩ <;> simp only [h']
        · exact .inl ⟨_, rfl⟩
        · exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
@[simp_sail]
def readBytesVec (size : Nat) (addr : Nat) :
    PreSailM Regs c ue ((Vector (BitVec 8) size) × Vector Bool nt) :=
  match size with
  | 0 => pure (default, default)
  | 1 => do
    let b ← readByte addr
    return (#v[b], default)
  | n + 1 => do
    let b ← readByte (addr + n)
    let (bytes, bool) ← readBytesVec n addr
    return (bytes.push b, bool)

/-- Fork (H3): append an event to the log; nothing else changes. -/
@[simp_sail]
def logEvent (e : Event) : PreSailM Regs c ue Unit :=
  modify fun s => { s with events := s.events.push e }

@[simp_sail]
def sail_mem_write (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) : PreSailM Regs c ue (Result (Option Bool) Arch.abort) := do
  let addr := req.pa.toNat
  logEvent (.memWrite addr n (req.va.map (·.toNat)) req.access_kind req.value req.tag)
  let b ← match req.value with
    | some v => writeBytes addr v
    | none => pure true
  pure (.Ok (some b))

@[simp_sail]
def sail_mem_read (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) : PreSailM Regs c ue (Result ((BitVec (8 * n)) × (Option Bool)) Arch.abort) := do
  let addr := req.pa.toNat
  logEvent (.memRead addr n (req.va.map (·.toNat)) req.access_kind req.tag)
  let value ← readBytes n addr
  pure (.Ok value)

@[simp_sail]
def sail_barrier (b : Arch.barrier) : PreSailM Regs c ue Unit := logEvent (.barrier b)
@[simp_sail]
def sail_barrier_ext {β : Type} [Repr β] (b : β) : PreSailM Regs c ue Unit := logEvent (.barrierExt (reprStr b))
@[simp_sail]
def sail_cache_op (op : Arch.cache_op) : PreSailM Regs c ue Unit := logEvent (.cacheOp op)
@[simp_sail]
def sail_tlbi (op : Arch.tlb_op) : PreSailM Regs c ue Unit := logEvent (.tlbi op)
@[simp_sail]
def sail_translation_start (ts : Arch.trans_start) : PreSailM Regs c ue Unit := logEvent (.translationStart ts)
@[simp_sail]
def sail_translation_end (te : Arch.trans_end) : PreSailM Regs c ue Unit := logEvent (.translationEnd te)
@[simp_sail]
def sail_take_exception (f : Arch.fault) : PreSailM Regs c ue Unit := logEvent (.takeException f)
@[simp_sail]
def sail_return_exception (pa : Arch.pa) : PreSailM Regs c ue Unit := logEvent (.returnException pa)

/-! Fork (H3): state-passing equations. Each hook only appends its event, so `eraseEvents` of the
result is the input's: proofs that ignore events rewrite with these and `eraseEvents_pushEvent`. -/
theorem logEvent_apply (e : Event) (s : SequentialState Regs c) :
    (logEvent e : PreSailM Regs c ue Unit) s = .ok () { s with events := s.events.push e } := rfl
theorem sail_barrier_apply (b : Arch.barrier) (s : SequentialState Regs c) :
    (sail_barrier b : PreSailM Regs c ue Unit) s = .ok () { s with events := s.events.push (.barrier b) } := rfl
theorem sail_cache_op_apply (op : Arch.cache_op) (s : SequentialState Regs c) :
    (sail_cache_op op : PreSailM Regs c ue Unit) s = .ok () { s with events := s.events.push (.cacheOp op) } := rfl
theorem sail_tlbi_apply (op : Arch.tlb_op) (s : SequentialState Regs c) :
    (sail_tlbi op : PreSailM Regs c ue Unit) s = .ok () { s with events := s.events.push (.tlbi op) } := rfl
theorem sail_translation_start_apply (ts : Arch.trans_start) (s : SequentialState Regs c) :
    (sail_translation_start ts : PreSailM Regs c ue Unit) s =
      .ok () { s with events := s.events.push (.translationStart ts) } := rfl
theorem sail_translation_end_apply (te : Arch.trans_end) (s : SequentialState Regs c) :
    (sail_translation_end te : PreSailM Regs c ue Unit) s =
      .ok () { s with events := s.events.push (.translationEnd te) } := rfl
theorem sail_take_exception_apply (f : Arch.fault) (s : SequentialState Regs c) :
    (sail_take_exception f : PreSailM Regs c ue Unit) s =
      .ok () { s with events := s.events.push (.takeException f) } := rfl
theorem sail_return_exception_apply (pa : Arch.pa) (s : SequentialState Regs c) :
    (sail_return_exception pa : PreSailM Regs c ue Unit) s =
      .ok () { s with events := s.events.push (.returnException pa) } := rfl
/-- A memory read is its event followed by the unchanged byte read. -/
theorem sail_mem_read_eq (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    (sail_mem_read req : PreSailM Regs c ue _) =
      (do logEvent (.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.tag)
          let value ← readBytes n req.pa.toNat
          pure (.Ok value)) := rfl
/-- A memory write is its event followed by the unchanged byte writes. -/
theorem sail_mem_write_eq (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    (sail_mem_write req : PreSailM Regs c ue _) =
      (do logEvent (.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag)
          let b ← match req.value with
            | some v => writeBytes req.pa.toNat v
            | none => pure true
          pure (.Ok (some b))) := rfl

@[simp_sail]
def read_ram (addr_size data_size : Nat) (_hex_ram addr : BitVec addr_size) : PreSailM Regs c ue (BitVec (8 * data_size)) := do
  let ⟨bytes, _⟩ ← readBytes data_size addr.toNat
  pure bytes

@[simp_sail]
def cycle_count (_ : Unit) : PreSailM Regs c ue Unit :=
  modify fun s => { s with cycleCount := s.cycleCount + 1 }

@[simp_sail]
def get_cycle_count (_ : Unit) : PreSailM Regs c ue Nat := do
  pure (← get).cycleCount

def print_effect (str : String) : PreSailM Regs c ue Unit :=
  modify fun s ↦ { s with sailOutput := s.sailOutput.push str }

def print_int_effect (str : String) (n : Int) : PreSailM Regs c ue Unit :=
  print_effect s!"{str}{n}\n"

def print_bits_effect {w : Nat} (str : String) (x : BitVec w) : PreSailM Regs c ue Unit :=
  print_effect s!"{str}{Sail.BitVec.toFormatted x}\n"

def print_endline_effect (str : String) : PreSailM Regs c ue Unit :=
  print_effect s!"{str}\n"

@[simp_sail]
def sailTryCatchE (e : ExceptT β (PreSailM Regs c ue) α) (h : ue → ExceptT β (PreSailM Regs c ue) α) : ExceptT β (PreSailM Regs c ue) α :=
  EStateM.tryCatch e fun e =>
    match e with
    | .User u => h u
    | _ => EStateM.throw e

section SailME

variable {Regs : Type}

instance: MonadExceptOf (Sail.Error ue) (PreSailME Regs c ue α) where
  throw e := MonadExcept.throw (.inl e)
  tryCatch x h := MonadExcept.tryCatch x (fun e => match e with | .inl e => h e | .inr _ => MonadExcept.throw e)

def PreSailME.run (m : PreSailME Regs c ue α α) : PreSailM Regs c ue α := do
  match (← ExceptT.run m) with
    | .error (.inr e) => pure e
    | .error (.inl e) => throw e
    | .ok e => pure e

def _root_.ExceptT.map_error [Monad m] (e : ExceptT ε m α) (f : ε → ε') : ExceptT ε' m α :=
  ExceptT.mk <| do
    match ← e.run with
    | .ok x => pure $ .ok x
    | .error e => pure $ .error (f e)

instance [∀ x, CoeT α x α'] :
    CoeT (PreSailME Regs c ue α β) e (PreSailME Regs c ue α' β) where
  coe := e.map_error (fun x => match x with | .inl e => .inl e | .inr e => .inr e)

def PreSailME.throw (e : α) : PreSailME Regs c ue α β :=
    MonadExceptOf.throw (Sum.inr (α := Sail.Error ue) e)

instance [Inhabited Regs] : Inhabited (SequentialState Regs trivialChoiceSource) where
  default := ⟨default, (), default, default, default, default, default, #[]⟩

/-- Only for running code (e.g. `unwrapValue`); proofs quantify over the state, hence the oracle. -/
instance [Inhabited Regs] : Inhabited (SequentialState Regs oracleChoiceSource) where
  default := ⟨default, (fun _ p => trivialChoiceSource.chooseAt p default (), 0), default, default, default,
    default, default, #[]⟩

end SailME

end Sail.ConcurrencyInterfaceV1.PreSail
