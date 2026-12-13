/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CallEventsV1Mem
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.Flat.FlatLE
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.ModelIface.Step.Shims

/-!
# A27 `MemCallFlatV1`: definitions

* `RealByte s va b`: the user view (`proj`, `el0ReadByte?`) shows byte `b` at `va`.
* `FlatStep c f v f'`: the flat meaning of the memory call `c` on the byte function `f`, returning
    `v`.
* `MemCallReady c s`: the plan side conditions of the call's access
    (the hypotheses of `ReadCallPlan` /
  `WriteCallPlan`), with no address wrap.
* `El0PAInjOn s S` (census A48): no other VA's EL0 data translation reaches the PA of a VA in `S`.
* `DescDisjoint s`: no EL0 data PA overlaps a descriptor byte that any walk reads.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Leak.FlatLE

namespace IsaWitness.Std.Leak
set_option autoImplicit false

@[expose] public section

/-- `b` is the byte at `va` in the user view of `s` (`(proj s).mem`). -/
def RealByte (s : State) (va : Nat) (b : BitVec 8) : Prop :=
  el0ReadByte? s (BitVec.ofNat 64 va) = some b

/-- `f` with the `n` little-endian bytes of `x` stored from `va`. -/
def leStore (f : Nat → BitVec 8) (va n x : Nat) : Nat → BitVec 8 :=
  fun a => if va ≤ a ∧ a < va + n then BitVec.ofNat 8 (x / 256 ^ (a - va)) else f a

/-- The flat meaning of a memory call on a byte function. -/
def FlatStep : {α : Type} → Mem.Call α → (Nat → BitVec 8) → α → (Nat → BitVec 8) → Prop
  | _, .read va size _, f, v, f' => v.toNat = leVal f va.toNat size ∧ f' = f
  | _, .readP va size _ _, f, v, f' => v.toNat = leVal f va.toNat size ∧ f' = f
  | _, .write va size _ x, f, _, f' => f' = leStore f va.toNat size x.toNat
  | _, .writeP va size _ _ x, f, _, f' => f' = leStore f va.toNat size x.toNat
  | _, .writePO va size _ _ _ x, f, _, f' => f' = leStore f va.toNat size x.toNat
  | _, .setExclusive _ _, f, _, f' => f' = f
  | _, .exclusivePass _ _, f, _, f' => f' = f
  | _, _, _, _, _ => False

/-- The bytes a `MemV1` call reads (`w = false`) or writes (`w = true`). -/
def accVAs (w : Bool) {α : Type} (c : Mem.Call α) : List Nat :=
  (memAccs c).flatMap fun (w', va, n) => if w' == w then (List.range n).map (va.toNat + ·) else []

/-- The read plan side conditions (`ReadCallPlan`'s hypotheses). -/
def ReadReady (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair : Bool) : Prop
    :=
  ∃ (C : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc C ∧ Mem.Store.DataLoadAcc acc ∧ Mem.Store.MemPremises s ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → n = 8 ∨ n = 16) ∧
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C) ∧
    Mem.Store.readPlan s va n = some plan ∧ Mem.Store.PlanOk s va acc n plan ∧
    (∀ i < n, ((Mem.Store.planUpd C.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome) ∧
    runVal (BigEndian acc.acctype) s = some false ∧
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → Mem.Store.isAligned va n = true) ∧
    va.toNat + n ≤ 2 ^ 64 ∧ va.getLsbD 55 = false

/-- The write plan side conditions (`WriteCallPlan`'s hypotheses). -/
def WriteReady (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair hi : Bool) :
    Prop :=
  ∃ (C : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc C ∧ Mem.Store.DataStoreAcc acc ∧ Mem.Store.MemPremises s ∧
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ (pair = true → (n = 8 ∨ n = 16) ∧ hi = false) ∧
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc C) ∧
    Mem.Store.writePlan s va n = some plan ∧ Mem.Store.PlanOk s va acc n plan ∧
    runVal (BigEndian acc.acctype) s = some false ∧
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → Mem.Store.isAligned va n = true) ∧
    va.toNat + n ≤ 2 ^ 64 ∧ va.getLsbD 55 = false

/-- An exclusive-monitor address check from `s0` (after the monitor flag write for
    `SetExclusiveMonitors`): the
check's access is in translation scope, LSE2 quantity at most 16 bytes, the translation succeeds at
    `s0`, and the
address is a lower-half one. -/
def MonReady (s0 : State) (op : MemOp) (va : BitVec 64) (sz : Int) : Prop :=
  ∃ (C : Cfg) (n pa : Nat) (u : Option LeafUpdate), sz = (n : Int) ∧ n ≤ 16 ∧
    InScope s0 va (Mem.ExclusiveMonitor.monitorAccess op s0) C ∧ Mem.Store.MemPremises s0 ∧
    SecurityEncodingValid s0.regs ∧
    okResult (translate C (memOf s0)
              (accessOf (Mem.ExclusiveMonitor.monitorAccess op s0) (IsAligned__1 va n)) va) =
      some (pa, u) ∧
    va.getLsbD 55 = false

/-- The plan side conditions of a memory call's access. -/
def MemCallReady : {α : Type} → Mem.Call α → State → Prop
  | _, .read va n acc, s => ReadReady s va acc n false
  | _, .readP va n acc pair, s => ReadReady s va acc n pair
  | _, .write va n acc _, s => WriteReady s va acc n false false
  | _, .writeP va n acc pair _, s => WriteReady s va acc n pair false
  | _, .writePO va n acc pair hi _, s => WriteReady s va acc n pair hi
  | _, .setExclusive va sz, s => MonReady (Mem.ExclusiveMonitor.monitorSetState s) .MemOp_LOAD va sz
  | _, .exclusivePass va sz, s => MonReady s .MemOp_STORE va sz
  | _, _, _ => True

/-- **(A48)** At `s`, no EL0 data translation of a VA that differs from one in `S` below the tag
    byte (bits 0..55)
reaches that VA's PA. Tagged aliases (TBI) are the same VA here. -/
def El0PAInjOn (s : State) (S : BitVec 64 → Prop) : Prop :=
  ∀ va, S va → ∀ va' pa, el0ReadPA? s va = some pa → el0ReadPA? s va' = some pa →
    va'.toNat % 2 ^ 56 = va.toNat % 2 ^ 56

/-- No EL0 data PA overlaps a descriptor byte that a data walk reads at `s` (EL0 data pages are not
    page tables). -/
def DescDisjoint (s : State) : Prop :=
  ∀ (x y : BitVec 64) (C : Cfg) (pa : Nat), cfgAt s y = some C → el0ReadPA? s x = some pa →
    ∀ a ∈ (translate C (memOf s) Mem.Store.readAccess y).reads, ∀ i < 8, pa ≠ a + i

/-- **A27 `MemCallFlatV1`.** A covered memory call that returns `v` from `s` to `t`, with its plan
    side conditions,
unaliased written VAs and EL0 data pages disjoint from the tables: its read bytes are visible; for
    any flat memory `f`
agreeing with the user view on the read bytes, some `f'` is the flat step's result, the user view of
    `t` shows `f'`
on the written bytes, and every lower-half (TTBR0, user) byte of the user view that is no written
    byte nor a tagged
alias of one (equal bits 0..55) is unchanged. The call's
access is a lower-half one (`MemCallReady`). -/
def MemCallFlatV1 : Prop :=
  ∀ {α : Type} (c : Mem.Call α), MemV1 c → ∀ (s t : State) (v : α), MemCallReady c s →
    El0PAInjOn s (fun va => va.toNat ∈ accVAs true c) → DescDisjoint s →
    c.run s = .ok v t →
    (∀ va ∈ accVAs false c, ∃ b, RealByte s va b) ∧
    ∀ f : Nat → BitVec 8, (∀ va ∈ accVAs false c, RealByte s va (f va)) →
      ∃ f', FlatStep c f v f' ∧ (∀ va ∈ accVAs true c, RealByte t va (f' va)) ∧
        (∀ va : BitVec 64, va.getLsbD 55 = false → (∀ x ∈ accVAs true c, va.toNat % 2 ^ 56 ≠ x % 2
                                                    ^ 56) →
          el0ReadByte? t va = el0ReadByte? s va)

end

end IsaWitness.Std.Leak
