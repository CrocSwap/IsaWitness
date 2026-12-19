/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedPhysicalRead
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedSingleNoSve
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.S3TypedWalkTraceV3

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

theorem read_traceV3 {s u t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {ad : AddressDescriptor} {ti : Option TranslationInfo} {ret : PhysMemRetStatus}
    {v : BitVec (8 * n)} (a : Access va n acc false) (hv : ad.vaddress = va)
    (ram : Cycle.DataMemoryBacked s) {c : Cfg} (cfg : cfgAt s va = some c) (aligned : Bool)
    (pref : EventsPrefix s u) (walk : ∀ e ∈ eventDelta s u, WalkEventV3 e)
    (reads : ∀ pa k len w tag, Event.memRead pa len w k tag ∈ eventDelta s u →
      pa ∈ (translate c (memOf s) (accessOf acc aligned) va).reads)
    (hG : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)) = false)
    (hU : (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb ad.paddress.address 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false)
    (read : PhysMemRead ad n acc ti u = .ok (ret, v) t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, n, false)] ∧
    Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) ∧ runBytesV3 s t = runBytes s t ∧
    ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes [(false, va, n)] := by
  obtain ⟨_, post, h3, h2⟩ :=
    physMemRead_nonGic_head_va ad n acc ti a.release.1 hG hU u t ret v read
  rw [hv] at h3 h2
  obtain ⟨e3, e2⟩ := quiet_before pref post (a.walk_eventsV3 ram cfg aligned walk reads)
  exact ⟨pref.trans post, e3.trans h3, single_noSve (e3.trans h3) (e2.trans h2)⟩

end TypedMem
end IsaWitness.Std.Leak
