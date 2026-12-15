/- SPDX-License-Identifier: Apache-2.0 -/
import IsaWitness.Std.MemModel.Check

/-!
# Kernel-Checked Litmus Smoke Tests (M4)

Proves canonical Armv8/v9 EL0 litmus outcomes directly against `Cat.Consistent`
using `Check.checkConsistent_sound` / `Check.checkConsistent_refute` and
Lean kernel `decide` (never `native_decide`, zero `sorry`, standard axioms only):

1. `mp_weak_allowed`      : `MP` (no barriers) allows `r0=1, r1=0`
2. `mp_dmb_forbidden`     : `MP+dmb.sys` forbids `r0=1, r1=0`
3. `mp_rel_acq_forbidden` : `MP+rel+acq` (`STLR`/`LDAR`) forbids `r0=1, r1=0`
4. `sb_weak_allowed`      : `SB` (store buffering, no barriers) allows `r0=0, r1=0`
5. `corr_forbidden`       : `CoRR` (coherence of read-read) forbids `r0=2, r1=1`
-/
namespace IsaWitness.Std.MemModel.Litmus

set_option autoImplicit false

private def addrX : Addr := 0x1000#64
private def addrY : Addr := 0x1008#64

private def mkInitW (a : Addr) : Event :=
  { kind := .write, isInit := true, tid := none, loc := some a, val := 0#64 }

private def mkW (t : ThreadId) (a : Addr) (v : BitVec 64) (inst : InstId) (rel : Bool := false) : Event :=
  { kind := .write, isRelease := rel, tid := some t, loc := some a, val := v, instId := inst }

private def mkR (t : ThreadId) (a : Addr) (v : BitVec 64) (inst : InstId) (acq : Bool := false) : Event :=
  { kind := .read, isAcquire := acq, tid := some t, loc := some a, val := v, instId := inst }

private def mkDmb (t : ThreadId) (inst : InstId) : Event :=
  { kind := .barrier .dmbFull, tid := some t, instId := inst }

private def relOfPairs {n : Nat} (ps : List (Nat × Nat)) : BRel n :=
  BRel.ofFn (fun i j => ps.any (fun p => p.1 == i.val && p.2 == j.val))

private def emptyExec {n : Nat} (evs : Fin n → Event) (po rf co : List (Nat × Nat)) : FinExec n :=
  { ev := evs
  , po := relOfPairs po
  , rf := relOfPairs rf
  , co := relOfPairs co
  , rmw := brEmpty
  , amo := brEmpty
  , lxsx := brEmpty
  , sm := brEmpty
  , iicoData := brEmpty
  , iicoCtrl := brEmpty
  , iicoOrder := brEmpty
  }

/-! ## 1. MP (no barriers): `r0=1, r1=0` is ALLOWED -/

/-- Events: 0=IW(x,0), 1=IW(y,0), 2=T0:W(x,1), 3=T0:W(y,1), 4=T1:R(y,1), 5=T1:R(x,0). -/
def mpWeak : FinExec 6 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkInitW addrX
      | 1 => mkInitW addrY
      | 2 => mkW 0 addrX 1#64 0
      | 3 => mkW 0 addrY 1#64 1
      | 4 => mkR 1 addrY 1#64 0
      | _ => mkR 1 addrX 0#64 1)
    [(2, 3), (4, 5)]
    [(3, 4), (0, 5)]
    [(0, 2), (1, 3)]

theorem mp_weak_allowed : Cat.Consistent Variant.gb10EL0 mpWeak.toCandidateExec :=
  Check.checkConsistent_sound Variant.gb10EL0 mpWeak (by decide)

/-! ## 2. MP+dmb.sys: `r0=1, r1=0` is FORBIDDEN -/

/-- Events: 0=IW(x), 1=IW(y), 2=T0:W(x,1), 3=T0:DMB, 4=T0:W(y,1), 5=T1:R(y,1), 6=T1:DMB, 7=T1:R(x,0). -/
def mpDmb : FinExec 8 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkInitW addrX
      | 1 => mkInitW addrY
      | 2 => mkW 0 addrX 1#64 0
      | 3 => mkDmb 0 1
      | 4 => mkW 0 addrY 1#64 2
      | 5 => mkR 1 addrY 1#64 0
      | 6 => mkDmb 1 1
      | _ => mkR 1 addrX 0#64 2)
    [(2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)]
    [(4, 5), (0, 7)]
    [(0, 2), (1, 4)]

theorem mp_dmb_forbidden : ¬ Cat.Consistent Variant.gb10EL0 mpDmb.toCandidateExec :=
  Check.checkConsistent_refute Variant.gb10EL0 mpDmb (by decide)

/-! ## 3. MP+rel+acq (`STLR`/`LDAR`): `r0=1, r1=0` is FORBIDDEN -/

def mpRelAcq : FinExec 6 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkInitW addrX
      | 1 => mkInitW addrY
      | 2 => mkW 0 addrX 1#64 0
      | 3 => mkW 0 addrY 1#64 1 (rel := true)
      | 4 => mkR 1 addrY 1#64 0 (acq := true)
      | _ => mkR 1 addrX 0#64 1)
    [(2, 3), (4, 5)]
    [(3, 4), (0, 5)]
    [(0, 2), (1, 3)]

theorem mp_rel_acq_forbidden : ¬ Cat.Consistent Variant.gb10EL0 mpRelAcq.toCandidateExec :=
  Check.checkConsistent_refute Variant.gb10EL0 mpRelAcq (by decide)

/-! ## 4. SB (store buffering, no barriers): `r0=0, r1=0` is ALLOWED -/

/-- Events: 0=IW(x), 1=IW(y), 2=T0:W(x,1), 3=T0:R(y,0), 4=T1:W(y,1), 5=T1:R(x,0). -/
def sbWeak : FinExec 6 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkInitW addrX
      | 1 => mkInitW addrY
      | 2 => mkW 0 addrX 1#64 0
      | 3 => mkR 0 addrY 0#64 1
      | 4 => mkW 1 addrY 1#64 0
      | _ => mkR 1 addrX 0#64 1)
    [(2, 3), (4, 5)]
    [(1, 3), (0, 5)]
    [(0, 2), (1, 4)]

theorem sb_weak_allowed : Cat.Consistent Variant.gb10EL0 sbWeak.toCandidateExec :=
  Check.checkConsistent_sound Variant.gb10EL0 sbWeak (by decide)

/-! ## 5. CoRR (coherence of read-read): `r0=2, r1=1` is FORBIDDEN -/

/-- Events: 0=IW(x), 1=T0:W(x,1), 2=T0:W(x,2), 3=T1:R(x,2), 4=T1:R(x,1). -/
def coRRBad : FinExec 5 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkInitW addrX
      | 1 => mkW 0 addrX 1#64 0
      | 2 => mkW 0 addrX 2#64 1
      | 3 => mkR 1 addrX 2#64 0
      | _ => mkR 1 addrX 1#64 1)
    [(1, 2), (3, 4)]
    [(2, 3), (1, 4)]
    [(0, 1), (0, 2), (1, 2)]

theorem corr_forbidden : ¬ Cat.Consistent Variant.gb10EL0 coRRBad.toCandidateExec :=
  Check.checkConsistent_refute Variant.gb10EL0 coRRBad (by decide)

end IsaWitness.Std.MemModel.Litmus
