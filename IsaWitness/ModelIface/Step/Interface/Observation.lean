/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section

namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
set_option autoImplicit false

/-- Erase the written value of a memory-write event. Everything else in an event is observable. -/
def eraseValue : Event → Event
  | .memWrite pa n va k _ tag => .memWrite pa n va k none tag
  | e => e

/-- The events a computation from `s` to `t` appended (the log is append-only). -/
def eventDelta (s t : State) : List Event :=
  (t.events.extract s.events.size t.events.size).toList

/-- One cycle's observation: input PC and its own events with write values erased. It keeps every
    physical
address touched (data, fetch, walk descriptor), translation starts and ends, hardware AF/DBM
    descriptor writes
(value erased), exception entries and returns, cache maintenance, TLBI and barriers. -/
def cycleLeak (s t : State) : BitVec 64 × List Event :=
  (s.regs._PC, (eventDelta s t).map eraseValue)

/-- Classify one event by access kind, retaining address and size. -/
inductive ObsItem where
  | fetch (pa size : Nat)
  | walkRead (pa size : Nat)
  | flagUpdate (pa size : Nat)
  | dataRead (va : Option Nat) (pa size : Nat)
  | dataWrite (va : Option Nat) (pa size : Nat)
  | archRead (pa size : Nat)
  | archWrite (pa size : Nat)
  | other (e : Event)

/-- Classify an event. Write values are dropped. -/
def ObsItem.ofEvent : Event → ObsItem
  | .memRead pa n _ (.AK_ifetch _) _ => .fetch pa n
  | .memRead pa n _ (.AK_ttw _) _ => .walkRead pa n
  | .memRead pa n va (.AK_arch (.SAcc_NT_GPR _)) _ => .dataRead va pa n
  | .memRead pa n va (.AK_explicit _) _ => .dataRead va pa n
  | .memRead pa n _ (.AK_arch _) _ => .archRead pa n
  | .memWrite pa n _ (.AK_ttw _) _ _ => .flagUpdate pa n
  | .memWrite pa n va (.AK_explicit _) _ _ => .dataWrite va pa n
  | .memWrite pa n _ _ _ _ => .archWrite pa n
  | e => .other e

/-- Typed per-cycle observation. -/
def typedLeak (s t : State) : BitVec 64 × List ObsItem :=
  (s.regs._PC, (eventDelta s t).map ObsItem.ofEvent)

/-! ## Low equivalence (Sail level) -/

/-- The PSTATE bits EL0 can set from a register value, as they sit in a saved program status (SPSR):
    N, Z, C, V
(31:28), TCO (25), DIT (24), SSBS (12). -/
def userPstateMask : BitVec 64 := 0xF3001000#64

/-- `base` with its user PSTATE bits taken from `src`. -/
def withUserBits (base src : BitVec 64) : BitVec 64 :=
  (base &&& ~~~userPstateMask) ||| (src &&& userPstateMask)

/-- `r1` with every EL0 user-content register taken from `r2`. User content is everything an EL0
    instruction can
write from a register value, plus the copies exception entry makes of it:
X0..X30, SP_EL0, the SIMD/FP/SVE/SME files (`_Z`, `_P`, `_FFR`, `_ZA`, `_ZT0`), FPSR, FPCR,
    TPIDR_EL0, TPIDR2_EL0, PSTATE.{N,Z,C,V,TCO,DIT,SSBS},
and those PSTATE bits inside SPSR_EL1 and SPSR_EL2
    (exception entry saves PSTATE there; EL2 for the EL2&0 host).
The admitted decoder write-footprint coverage is a separate obligation. -/
def userContentOf (r1 r2 : Regs) : Regs :=
  let r := { r1 with
    gpr := r2.gpr, SP_EL0 := r2.SP_EL0, _Z := r2._Z, _P := r2._P, _ZA := r2._ZA, _FFR := r2._FFR,
    _ZT0 := r2._ZT0, FPSR := r2.FPSR, FPCR := r2.FPCR,
    PSTATE :=
      { r1.PSTATE with
          N := r2.PSTATE.N, Z := r2.PSTATE.Z, C := r2.PSTATE.C, V := r2.PSTATE.V,
          TCO := r2.PSTATE.TCO, DIT := r2.PSTATE.DIT, SSBS := r2.PSTATE.SSBS } }
  let r := Register.TPIDR_EL0.set (Register.TPIDR_EL0.get r2) r
  let r := Register.TPIDR2_EL0.set (Register.TPIDR2_EL0.get r2) r
  let r := Register.SPSR_EL1.set
      (withUserBits (Register.SPSR_EL1.get r1) (Register.SPSR_EL1.get r2)) r
  Register.SPSR_EL2.set (withUserBits (Register.SPSR_EL2.get r1) (Register.SPSR_EL2.get r2)) r

/-- Register files equal except EL0 user content. -/
def UserContentRegsEq (r1 r2 : Regs) : Prop := r2 = userContentOf r1 r2

/-- Two states agree on everything public: registers outside user content, memory outside the secret
    physical
bytes `D`, and every other state field (oracle choice state, events, cycle count, output). -/
structure LowEq (D : Nat → Prop) (s1 s2 : State) : Prop where
  regs : UserContentRegsEq s1.regs s2.regs
  mem  : ∀ pa, ¬ D pa → s1.mem.get? pa = s2.mem.get? pa
  /-- Every other field is equal except the event log, which the model never reads (the observation
      is the
  per-cycle delta, compared in
      `cycleLeak`). REVIEW: `sailOutput` is kept equal; no EL0 path writes it in scope. -/
  rest : { s1 with regs := s2.regs, mem := s2.mem, events := s2.events } = s2

/-! ## Event classification -/

/-- Physical bytes a memory read event covers. -/
def readBytes : Event → List Nat
  | .memRead pa n _ _ _ => List.range' pa n
  | _ => []

/-- Physical bytes a memory write event covers. -/
def writeBytes : Event → List Nat
  | .memWrite pa n _ _ _ _ => List.range' pa n
  | _ => []

/-- Is the access an explicit (data) access? -/
def isExplicit : Access_kind arm_acc_type → Bool
  | .AK_arch (.SAcc_NT_GPR _) => true
  | .AK_explicit _ => true
  | _ => false

/-- The pre-translation operands of a cache-maintenance operation: kind, scope, cache type, the
    register value,
the VA and the set/way/level fields. The physical address, shareability and the `translated` flag
    come out of
translation and are deliberately left out. -/
abbrev CacheOperands :=
  AccessType × CacheOp × CacheOpScope × CacheType × BitVec 64 × BitVec 64 × Int × Int × Int

def cacheOperands (r : CacheRecord) : CacheOperands :=
  (r.acctype, r.cacheop, r.opscope, r.cachetype, r.regval, r.vaddress, r.setnum, r.waynum, r.level)

end IsaWitness.Std.Leak
