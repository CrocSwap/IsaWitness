/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Translate.Internal.Equiv

@[expose] public section

/-!
# Properties of translation (statement draft 2)

Stated on the specification; each transfers to the model through `TranslateEquiv`. Statements only: each is a
`def … : Prop` posted for review, nothing is proved here. Model-side facts (choice state, cycle count and output
kept) are part of `TranslateEquiv` itself and are not repeated here.
-/

namespace IsaWitness.Std.Translate
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- Two memories agree on the 8 bytes at each of the addresses. -/
def AgreeOn (as : List Nat) (m m' : PhysMem) : Prop := ∀ a ∈ as, ∀ i < 8, m (a + i) = m' (a + i)

/-- P1 (read set / locality): a translation depends on memory only through the descriptors it reads. (Two model
states with the same configuration and the same bytes at those reads therefore translate alike, through
`TranslateEquiv`.) -/
def ReadSetLocal : Prop :=
  ∀ (c : Cfg) (acc : Access) (va : BitVec 64) (m m' : PhysMem),
    AgreeOn (translate c m acc va).reads m m' → translate c m' acc va = translate c m acc va

/-- P2 (bounded walk): at most one descriptor per level, from the start level down. -/
def ReadsBounded : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64), (translate c m acc va).reads.length ≤ 4 - c.startLevel

/-- P3 (flag-update effect): the only memory change is to the leaf just read. It may set AF (bit 10, only with
hardware AF management) and clear AP[2] (bit 7, only for a write to a DBM-writable leaf); the two are independent
choices on a faulting access. No other bit changes. -/
def UpdateIsFlags : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) (alt : Alt) (u : LeafUpdate),
    alt ∈ (translate c m acc va).alts → alt.update = some u →
      (∃ l d t, (translate c m acc va).leaf = some (l, u.addr, d, t) ∧ u.old = d) ∧
      u.addr ∈ (translate c m acc va).reads ∧ u.old = readDesc m c.ee u.addr ∧
      (u.new ^^^ u.old) &&& ~~~((1#64 <<< 10) ||| (1#64 <<< 7)) = 0 ∧
      (u.new.getLsbD 10 ≠ u.old.getLsbD 10 → u.new.getLsbD 10 = true ∧ c.ha = true) ∧
      (u.new.getLsbD 7 ≠ u.old.getLsbD 7 → u.new.getLsbD 7 = false ∧ acc.write = true ∧
        c.dbmWritable u.old.toNat = true)

/-- P4 (permissions): a successful translation grants the access asked for, by the leaf's effective permissions
(including DBM). -/
def OkPermits : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) (alt : Alt) (pa : Nat) (a : Attrs) (nG gp : Bool),
    alt ∈ (translate c m acc va).alts → alt.outcome = .ok pa a nG gp →
    ∃ lvl addr d t, (translate c m acc va).leaf = some (lvl, addr, d, t) ∧
      (if acc.fetch then (c.el0Perms t d.toNat).x = true
       else (acc.read → (c.el0Perms t d.toNat).r = true) ∧ (acc.write → (c.el0Perms t d.toNat).w = true))

/-- P5 (fault ⇒ no update): outside the named UNPREDICTABLE cases, a faulting translation changes no memory; and a
fault before the walk reaches a leaf never does. -/
def FaultNoUpdate : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) (alt : Alt) (k : FaultKind) (l : Nat),
    alt ∈ (translate c m acc va).alts → alt.outcome = .fault k l →
    ((translate c m acc va).residuals = [] ∨ (translate c m acc va).leaf = none) → alt.update = none

/-- P6 (determinism outside residuals): with no UNPREDICTABLE choice there is exactly one allowed result. -/
def SingleAlt : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64),
    (translate c m acc va).residuals = [] → (translate c m acc va).alts.length = 1

/-- P7 (walk faults): the walk reaches no leaf exactly when the outcome is a translation, address-size or
access-flag fault, which is then the only allowed result. This is the spec side of `RegsAfter`: `InGuardedPage`
changes only on a fetch that reached a leaf. -/
def NoLeafIsWalkFault : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64),
    (translate c m acc va).leaf = none ↔
      ∃ k l, (translate c m acc va).alts = [{ outcome := .fault k l, update := none }] ∧
        (k = .translation ∨ k = .addressSize ∨ k = .accessFlag)

/-- P8 (stable after update): translating again after the update of an allowed successful result gives the same
outcome and no further update (no concurrent writer). -/
def UpdateIdempotent : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) (alt : Alt) (u : LeafUpdate) (pa : Nat) (a : Attrs)
    (nG gp : Bool),
    alt ∈ (translate c m acc va).alts → alt.outcome = .ok pa a nG gp → alt.update = some u →
    let m' : PhysMem := fun x =>
      if u.addr ≤ x ∧ x < u.addr + 8 then
        BitVec.ofNat 8 (u.new.toNat >>> (8 * (if c.ee then 7 - (x - u.addr) else x - u.addr))) else m x
    { outcome := .ok pa a nG gp, update := none } ∈ (translate c m' acc va).alts

/-- P9 (page-granular output): the output address keeps the VA's offset within the granule. -/
def OffsetKept : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) (alt : Alt) (pa : Nat) (a : Attrs) (nG gp : Bool),
    alt ∈ (translate c m acc va).alts → alt.outcome = .ok pa a nG gp →
    pa % 2 ^ granuleBits c.tgx = va.toNat % 2 ^ granuleBits c.tgx

/-- The well-formedness every configuration from `cfgAt` has (proved: `cfgAt_wf`): the input range is at most 56
bits and at least one granule (the model's TxSZ bounds, MinTxSZ ≥ 8 and MaxTxSZ ≤ 48), and the output range is at
least one granule (the model's output size is at least 32 bits). -/
def Cfg.WF (c : Cfg) : Prop := 8 ≤ c.txsz ∧ granuleBits c.tgx ≤ c.iaBits ∧ granuleBits c.tgx ≤ c.oaBits

/-- P10 (page uniformity): two VAs in the same granule-sized page read the same descriptors, reach the same leaf,
and have the same allowed results up to the offset within the page. -/
def PageUniform : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va va' : BitVec 64),
    c.WF → va.toNat >>> granuleBits c.tgx = va'.toNat >>> granuleBits c.tgx →
    (translate c m acc va').reads = (translate c m acc va).reads ∧
    (translate c m acc va').leaf = (translate c m acc va).leaf ∧
    (translate c m acc va').residuals = (translate c m acc va).residuals ∧
    (translate c m acc va').alts.map (fun alt => match alt.outcome with
        | .ok pa a nG gp => ({ alt with outcome := .ok (pa >>> granuleBits c.tgx) a nG gp } : Alt)
        | _ => alt) =
      (translate c m acc va).alts.map (fun alt => match alt.outcome with
        | .ok pa a nG gp => ({ alt with outcome := .ok (pa >>> granuleBits c.tgx) a nG gp } : Alt)
        | _ => alt)

/-- P11 (top-byte ignore): when TBI applies to the access (for a fetch, only without TBID), the tag byte
(VA[63:56]) does not affect translation. -/
def TagInsensitive : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : Access) (va va' : BitVec 64),
    c.WF → c.tbi = true → !(acc.fetch && c.tbid) = true → va.setWidth 56 = va'.setWidth 56 →
    translate c m acc va' = translate c m acc va

end IsaWitness.Std.Translate
