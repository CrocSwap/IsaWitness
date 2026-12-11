/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVA
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2

/-!
# `CallEventsV1`: the two call kinds where the real and the IM bytes differ by definition (evidence for v2')

`CallEventsV1` compares the real bytes of a call (`runBytes`, explicit data events by `dataVATraceV2`) with the bytes
of the IM's access list (`accBytes`, CertiFFI's `imBytes` of `Mem.access?` / `LoggedCall.access?`). For two kinds
they differ for every run, so `CycleObsAgrees` cannot hold for them as v2 is stated:

* **M1, atomics** (`Mem.Call.atomic`). `MemAtomic` reads, then writes, the location. Both are explicit events (GPR).
  The IM logs one access, `⟨true, va, k / 8⟩` (write only), so the real read bytes `(false, va + i)` have no IM
  counterpart. `m1_atomic_events` is the event-level fact; `m1_memAtomic_reads` is the model fact: every
  successful release atomic run's trace starts with a read at `va`.
* **M2, DC ZVA** (`LoggedCall.access?` of `.userSys (.dcZva _)`). The zeroing write has access type `DCZero`, kind
  `AK_arch (SAcc_DCZero ())`, which `isExplicitV2` drops: no real bytes (`m2_dcZero_events`). The IM logs a
  write of the whole block (`m2_im_bytes`).

Boss's recommendation (to Doug with v2'): M1 (a) the IM logs an atomic as a read plus a write; M2 (a) a Leak V3
that counts DC ZVA's write as observed.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Leak
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

private theorem read_byte_mem {x : Option Nat × Nat × Bool} {l : List (Option Nat × Nat × Bool)} (va : BitVec 64)
    (hx : x = (some va.toNat, x.2.1, false)) (hl : x ∈ l) (hn : 0 < x.2.1) :
    (false, some va.toNat) ∈ traceBytes l := by
  unfold traceBytes
  refine List.mem_flatMap.2 ⟨x, hl, ?_⟩
  rw [hx]
  simp only [List.mem_map, List.mem_range]
  exact ⟨0, hn, by simp [Nat.mod_eq_of_lt va.isLt]⟩

private theorem accBytes_write_only (va : BitVec 64) (len : Nat) (b : VByte) (hb : b ∈ accBytes [(true, va, len)]) :
    b.1 = true := by
  simp only [accBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map, List.mem_range] at hb
  obtain ⟨_, _, rfl⟩ := hb
  rfl

public section

/-- **M1, event level.** An atomic's read-then-write explicit event pair has the read byte at `va`; the IM's
write-only access has no read byte. -/
theorem m1_atomic_events (pa n : Nat) (va : BitVec 64) (ek ek' : Explicit_access_kind) (tag tag' : Bool)
    (v : Option (BitVec (8 * n))) (hn : 0 < n) :
    (false, some va.toNat) ∈ traceBytes (dataVATraceV2
      [.memRead pa n (some va.toNat) (.AK_explicit ek) tag, .memWrite pa n (some va.toNat) (.AK_explicit ek') v tag']) ∧
    ∀ len, (false, some va.toNat) ∉ accBytes [(true, va, len)] := by
  refine ⟨?_, fun len h => Bool.false_ne_true (accBytes_write_only va len _ h)⟩
  rw [show ([.memRead pa n (some va.toNat) (.AK_explicit ek) tag,
      .memWrite pa n (some va.toNat) (.AK_explicit ek') v tag'] : List Event) =
      [.memRead pa n (some va.toNat) (.AK_explicit ek) tag] ++ [.memWrite pa n (some va.toNat) (.AK_explicit ek') v tag']
      from rfl, dataVATraceV2_append, dataVATraceV2_memRead_explicit, dataVATraceV2_memWrite_explicit]
  exact read_byte_mem va (x := (some va.toNat, n, false)) rfl (by simp) hn

/-- **M1, model level.** Every successful release `MemAtomic` run's explicit trace starts with a read at `va`. When
that read has a positive width, its byte `(false, va)` is a real byte that no write-only IM access has. -/
theorem m1_memAtomic_reads {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor)
    (hel : acc.el = EL0) (hrelAcc : isReleaseAccType acc) (s t : State) (v : BitVec k)
    (hrel : DataMemRelease s) (h1 : MemAtomic va cmp op acc s = .ok v t) :
    ∃ n, (dataVATraceV2 (eventDelta s t)).head? = some (some va.toNat, n, false) ∧
      (0 < n → (false, some va.toNat) ∈ runBytes s t ∧ ∀ len, (false, some va.toNat) ∉ accBytes [(true, va, len)]) := by
  obtain ⟨_, n, hh⟩ := memAtomic_head_va va cmp op acc hel hrelAcc s t v hrel h1
  refine ⟨n, hh, fun hn => ⟨?_, fun len h => Bool.false_ne_true (accBytes_write_only va len _ h)⟩⟩
  have hm : (some va.toNat, n, false) ∈ dataVATraceV2 (eventDelta s t) := List.mem_of_mem_head? hh
  exact read_byte_mem va (x := (some va.toNat, n, false)) rfl hm hn

/-- **M2, event level.** A write with access type `DCZero` (DC ZVA's zeroing write) is not an explicit data event:
it contributes no real bytes. -/
theorem m2_dcZero_events (pa n : Nat) (va : Option Nat) (acc : AccessDescriptor)
    (h : acc.acctype = .AccessType_DCZero) (v : Option (BitVec (8 * n))) (tag : Bool) :
    dataVATraceV2 [.memWrite pa n va (AccessDescriptor_to_Access_kind acc) v tag] = [] := by
  rw [dataVATraceV2_memWrite]
  simp [AccessDescriptor_to_Access_kind, h, isExplicitV2]

/-- **M2, IM side.** The IM's DC ZVA access (a write of the block, positive length) has bytes. -/
theorem m2_im_bytes (va : BitVec 64) (len : Nat) (hl : 0 < len) :
    (true, some va.toNat) ∈ accBytes [(true, va, len)] := by
  simp only [accBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map, List.mem_range]
  exact ⟨0, hl, by simp⟩

end

end IsaWitness.Std.Leak
