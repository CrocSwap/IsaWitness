/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.L2.CAS
import IsaWitness.ModelIface.Arch.Translate.Defs.L2.CAS
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop1

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

-- CORE: connect Sail byte stores and the descriptor compare-and-swap to
-- the walk specification's endian-aware map update and event trace.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

private theorem cast64 (v : BitVec 64) : (Sail.BitVec.castWidth v : BitVec 64) = v := by
  apply BitVec.eq_of_toNat_eq
  exact castWidth_toNat _ rfl

private theorem reverse64_byte (data : BitVec 64) (i : Fin 8) :
    (reverse_endianness data).extractLsb' (8 * i.val) 8 =
      data.extractLsb' (8 * (7 - i.val)) 8 := by
  let packed := data.extractLsb' 0 8 ++ (data.extractLsb' 8 8 ++ (data.extractLsb' 16 8 ++
    (data.extractLsb' 24 8 ++ (data.extractLsb' 32 8 ++ (data.extractLsb' 40 8 ++
      (data.extractLsb' 48 8 ++ data.extractLsb' 56 8))))))
  have hp : reverse_endianness data = (Sail.BitVec.castWidth packed : BitVec 64) := rfl
  rw [hp, cast64]
  unfold packed
  have positions : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases positions with h | h | h | h | h | h | h | h <;>
    simp (disch := decide) only [h, Nat.reduceSub, Nat.reduceMul,
      BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_eq_self]

set_option maxHeartbeats 500000 in
private theorem writeBytes8_ok (addr : Nat) (prev new : BitVec 64) (bigEndian : Bool) (s : State) :
    (PreSail.writeBytes (n := 8) addr (if bigEndian then reverse_endianness new else new) : SailM
        Bool) s =
      .ok true { s with mem := applyUpdate bigEndian s.mem (some ⟨addr, prev, new⟩) } := by
  have byte (i : Fin 8) :
      (if bigEndian then reverse_endianness new else new).extractLsb' (8 * i.val) 8 =
        BitVec.ofNat 8 (new.toNat >>> (8 * (if bigEndian then 7 - i.val else i.val))) := by
    cases bigEndian
    · rfl
    · simp only [ite_true]
      rw [reverse64_byte]
      rfl
  unfold PreSail.writeBytes applyUpdate
  simp only [byte]
  rfl

omit hMF in
private def descWriteEvent (desc : AddressDescriptor) (acc : AccessDescriptor) (data : BitVec 64) :
    Event :=
  .memWrite desc.paddress.address.toNat 8 ((some desc.vaddress).map (·.toNat))
    (AccessDescriptor_to_Access_kind acc) (some data) none

private theorem physMemWrite8_ok (desc : AddressDescriptor) (acc : AccessDescriptor) (ti :
    TranslationInfo)
    (prev new : BitVec 64) (be : Bool) (s : State) (uart : desc.paddress.address.toNat >>> 16 ≠
        UART_BASE.toNat) :
    PhysMemWrite desc 8 acc (some ti) (if be then reverse_endianness new else new) s =
      .ok (CreatePhysMemRetStatus Fault.Fault_None)
        { s with mem := applyUpdate be s.mem (some ⟨desc.paddress.address.toNat, prev, new⟩),
                 events := s.events.push (descWriteEvent desc acc (if be then reverse_endianness new
                     else new)) } := by
  unfold PhysMemWrite
  simp only [Nat.reduceBEq, Bool.false_and, Bool.false_eq_true, ite_false]
  split
  · rename_i hc
    exfalso; apply uart
    simp only [beq_iff_eq] at hc
    have h := congrArg BitVec.toNat hc
    simp [Sail.BitVec.extractLsb, ZeroExtend1, Sail.BitVec.castWidth, Sail.Int.toNatChecked,
      Sail.BitVec.zeroExtend, BitVec.extractLsb_toNat] at h
    have hp := desc.paddress.address.isLt
    have hu := UART_BASE.isLt
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega),
      Nat.mod_eq_of_lt (by omega)] at h
    exact h
  · simp only [ConcurrencyInterfaceV1.sail_mem_write, PreSail.sail_mem_write, PreSail.logEvent,
      descWriteEvent, write_request, bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, pure, EStateM.pure, cast64]
    rw [writeBytes8_ok _ prev new be]

/-- A 64-bit stage-1 descriptor CAS on ordinary memory. The matching read compares in the
walk's byte order, then one physical write implements the specified update. -/
theorem memSwap_ok (ee : BitVec 1) (prev new : BitVec 64) (da : AccessDescriptor) (pa :
    AddressDescriptor)
    (ti : TranslationInfo) (f : FaultRecord) (s : State)
    (hrme : ∀ t : State, t.regs = s.regs → HaveRME () t = .ok false t)
    (present : DescPresent s pa.paddress.address.toNat)
    (expected : readDesc (memOf s) (ee == 1#1) pa.paddress.address.toNat = prev) :
    Runs (AArch64_MemSwapTableDesc f prev new ee da pa ti) s fun r t =>
      r = (f, new) ∧ ∃ read write,
        IsDescRead pa.paddress.address.toNat read ∧ IsDescWrite pa.paddress.address.toNat write ∧
        t.regs = s.regs ∧
        t.mem = applyUpdate (ee == 1#1) s.mem (some ⟨pa.paddress.address.toNat, prev, new⟩) ∧
        t.events.toList = s.events.toList ++ [read, write] ∧
        t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount ∧
        t.sailOutput = s.sailOutput ∧ t.tags = s.tags := by
  obtain ⟨gic, uart, bytes⟩ := present
  obtain ⟨b0, h0⟩ := bytes 0 (by decide)
  obtain ⟨b1, h1⟩ := bytes 1 (by decide)
  obtain ⟨b2, h2⟩ := bytes 2 (by decide)
  obtain ⟨b3, h3⟩ := bytes 3 (by decide)
  obtain ⟨b4, h4⟩ := bytes 4 (by decide)
  obtain ⟨b5, h5⟩ := bytes 5 (by decide)
  obtain ⟨b6, h6⟩ := bytes 6 (by decide)
  obtain ⟨b7, h7⟩ := bytes 7 (by decide)
  let addr := pa.paddress.address.toNat
  let read := Event.memRead addr 8 ((some pa.vaddress).map (·.toNat))
    (AccessDescriptor_to_Access_kind da) false
  let big := ee == 1#1
  let bits := readDesc (memOf s) false addr
  let size := Int.toNatChecked ((Int.ofNat (Sail.BitVec.length prev)).ediv 8)
  have sizeOk : size = 8 := by
    unfold size
    simp only [Sail.BitVec.length, BitVec.length]
    decide
  let readBits : BitVec (8 * size) := Sail.BitVec.castWidth bits
  have readSized (n : Nat) (hn : n = 8) (t : State) (hm : t.mem = s.mem) :
      PhysMemRead pa n da (some ti) t =
        .ok (CreatePhysMemRetStatus Fault.Fault_None, Sail.BitVec.castWidth bits)
          { t with events := t.events.push read } := by
    subst n
    rw [cast64]
    have r := physMemRead8_ok (s := t) pa da (some ti) gic uart
      (hm ▸ h0) (hm ▸ h1) (hm ▸ h2) (hm ▸ h3) (hm ▸ h4) (hm ▸ h5) (hm ▸ h6) (hm ▸ h7)
    have hmem : memOf t = memOf s := by unfold memOf; rw [hm]
    rwa [hmem] at r
  have compare : (if big then reverse_endianness bits else bits) = prev := by
    unfold bits big
    split
    · rw [reverse_readDesc]
      simpa only [*] using expected
    · rename_i h
      have off := Bool.eq_false_iff.mpr h
      simpa only [off] using expected
  let ordered := if big then reverse_endianness new else new
  let write := descWriteEvent pa da ordered
  have writeMem (t : State) : PhysMemWrite pa (Int.toNatChecked (((64 : Nat) : Int).ediv 8))
      da (some ti) ordered t = .ok (CreatePhysMemRetStatus Fault.Fault_None)
        { t with mem := applyUpdate big t.mem (some ⟨addr, prev, new⟩), events := t.events.push
                   write } :=
    physMemWrite8_ok pa da ti prev new big t uart
  unfold AArch64_MemSwapTableDesc
  apply Runs.run
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ 1406) fun l _ h => ?_))
  refine RunsE.map _ (RunsE.liftFrame (FrameOk.undefBvAt l 64) fun _ _ q => ?_)
  have frame₁ := h.trans q
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ 1407) fun l _ h => ?_))
  refine RunsE.liftFrame (FrameOk.undefBool l) fun isWrite u q => ?_
  have frame₂ := frame₁.trans (h.trans q)
  refine RunsE.bind (RunsE.lift ⟨false, u, hrme u frame₂.1, ?_⟩)
  simp only [Bool.false_eq_true, ite_false]
  refine RunsE.bind (RunsE.pure ?_)
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ 1408) fun l _ h => ?_))
  refine RunsE.map _ (RunsE.liftFrame (FrameOk.undefBvAt l 64) fun _ _ q => ?_)
  have frame₃ := frame₂.trans (h.trans q)
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ 1409) fun l _ h => ?_))
  refine RunsE.liftFrame (FrameOk.ofQuiet (Quiet.physMemRetStatus l)) fun _ v q => ?_
  have frame := frame₃.trans (h.trans q)
  let readState := { v with events := v.events.push read }
  refine RunsE.bind (RunsE.map _ (RunsE.lift ⟨_, readState, readSized size sizeOk v frame.2.1, ?_⟩))
  dsimp only
  refine RunsE.bind (x := pure (f, isWrite)) (RunsE.pure ?_)
  dsimp only
  have castRead : (Sail.BitVec.castWidth readBits : BitVec (8 * (64 / 8))) = bits := by
    apply BitVec.eq_of_toNat_eq
    rw [castWidth_toNat _ (by rw [sizeOk])]
    unfold readBits
    rw [castWidth_toNat _ (by rw [sizeOk])]
  have cmp : ((if ee == 1#1 then
        reverse_endianness (Sail.BitVec.castWidth (Sail.BitVec.castWidth readBits : BitVec (8 * (64
            / 8))))
      else Sail.BitVec.castWidth (Sail.BitVec.castWidth readBits : BitVec (8 * (64 / 8)))) == prev)
             = true := by
    rw [castRead, cast64, compare, BEq.rfl]
  rw [ite_eq_left cmp]
  let final := { readState with
    mem := applyUpdate big readState.mem (some ⟨addr, prev, new⟩)
    events := readState.events.push write }
  have writeSized (n : Nat) (hn : n = 8) :
      PhysMemWrite pa n da (some ti) (Sail.BitVec.castWidth ordered) readState =
        .ok (CreatePhysMemRetStatus Fault.Fault_None) final := by
    subst n
    rw [cast64]
    exact writeMem readState
  refine RunsE.bind (RunsE.lift ⟨CreatePhysMemRetStatus Fault.Fault_None, final, writeSized size
      sizeOk, ?_⟩)
  refine RunsE.bind (x := pure f) (RunsE.pure ?_)
  refine RunsE.pure ⟨rfl, read, write, ⟨_, _, rfl⟩, ⟨_, _, _, _, rfl⟩,
    frame.1, ?_, ?_, frame.2.2.2.1, frame.2.2.2.2.1, frame.2.2.2.2.2.1, True.intro⟩
  · simp only [final, readState, frame.2.1, big, addr]
  · simp only [final, readState, Array.toList_push, frame.2.2.1, List.append_assoc,
      List.singleton_append]

end IsaWitness.Std.Translate.Proof
