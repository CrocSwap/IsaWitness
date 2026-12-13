module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem readByte_ok {s : State} {a : Nat} {b : BitVec 8} (h : s.mem.get? a = some b) :
    (PreSail.readByte a : SailM (BitVec 8)) s = .ok b s := by
  have h' : s.mem[a]? = some b := h
  simp [PreSail.readByte, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h', pure,
      EStateM.pure]

theorem memOf_eq {s : State} {a : Nat} {b : BitVec 8} (h : s.mem.get? a = some b) : memOf s a = b :=
    by
  have h' : s.mem[a]? = some b := h
  simp [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, h']

theorem or_shift_eq_add {x b k : Nat} (hx : x < 2 ^ k) : x ||| b <<< k = x + b * 2 ^ k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]

theorem shift_or_eq_add {x b k : Nat} (hx : x < 2 ^ k) : b <<< k ||| x = b * 2 ^ k + x := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]

theorem readBytes8_ok {s : State} {a : Nat} {b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8}
    (h0 : s.mem.get? a = some b0) (h1 : s.mem.get? (a + 1) = some b1) (h2 : s.mem.get? (a + 2) =
        some b2)
    (h3 : s.mem.get? (a + 3) = some b3) (h4 : s.mem.get? (a + 4) = some b4) (h5 : s.mem.get? (a + 5)
        = some b5)
    (h6 : s.mem.get? (a + 6) = some b6) (h7 : s.mem.get? (a + 7) = some b7) :
    (PreSail.readBytes 8 a : SailM (BitVec 64 × Option Bool)) s =
      .ok (readDesc (memOf s) false a, none) s := by
  simp only [PreSail.readBytes, bind, EStateM.bind, pure, EStateM.pure, Nat.add_assoc]
  simp only [Nat.reduceAdd]
  simp only [readByte_ok h0, readByte_ok h1, readByte_ok h2, readByte_ok h3, readByte_ok h4,
      readByte_ok h5,
    readByte_ok h6, readByte_ok h7, EStateM.Result.ok.injEq, Prod.mk.injEq, and_true]
  simp only [readDesc, memOf_eq h0, memOf_eq h1, memOf_eq h2, memOf_eq h3, memOf_eq h4, memOf_eq h5,
      memOf_eq h6,
    memOf_eq h7, Nat.add_zero, List.range, List.range.loop, List.foldl, Bool.false_eq_true,
        ite_false]
  apply BitVec.eq_of_toNat_eq
  have l0 := b0.isLt; have l1 := b1.isLt; have l2 := b2.isLt; have l3 := b3.isLt
  have l4 := b4.isLt; have l5 := b5.isLt; have l6 := b6.isLt; have l7 := b7.isLt
  simp only [BitVec.append_eq, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_or]
  simp only [Nat.mul_zero, Nat.shiftLeft_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd]
  simp only [Nat.reducePow] at l0 l1 l2 l3 l4 l5 l6 l7
  simp (disch := (simp only [Nat.reducePow]; omega)) only [shift_or_eq_add, or_shift_eq_add]
  simp only [Nat.reducePow]
  omega

/-- A physical read of 8 present bytes outside the model's MMIO pages: status OK, the spec's
descriptor value, and
one `memRead` event. -/
theorem physMemRead8_ok {s : State} (desc : AddressDescriptor) (acc : AccessDescriptor)
    (ti : Option TranslationInfo) {b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8}
    (hG : desc.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat)
    (hU : desc.paddress.address.toNat >>> 16 ≠ UART_BASE.toNat)
    (h0 : s.mem.get? desc.paddress.address.toNat = some b0)
    (h1 : s.mem.get? (desc.paddress.address.toNat + 1) = some b1)
    (h2 : s.mem.get? (desc.paddress.address.toNat + 2) = some b2)
    (h3 : s.mem.get? (desc.paddress.address.toNat + 3) = some b3)
    (h4 : s.mem.get? (desc.paddress.address.toNat + 4) = some b4)
    (h5 : s.mem.get? (desc.paddress.address.toNat + 5) = some b5)
    (h6 : s.mem.get? (desc.paddress.address.toNat + 6) = some b6)
    (h7 : s.mem.get? (desc.paddress.address.toNat + 7) = some b7) :
    PhysMemRead desc 8 acc ti s =
      .ok (CreatePhysMemRetStatus Fault.Fault_None, readDesc (memOf s) false
          desc.paddress.address.toNat)
        { s with events := s.events.push (.memRead desc.paddress.address.toNat 8
            ((some desc.vaddress).map (·.toNat)) (AccessDescriptor_to_Access_kind acc) false) } :=
                by
  unfold PhysMemRead
  split
  · rename_i hc
    exfalso; apply hG
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have := congrArg BitVec.toNat hc.2
    simp [Sail.BitVec.extractLsb, ZeroExtend1, Sail.BitVec.castWidth, Sail.Int.toNatChecked,
      Sail.BitVec.zeroExtend, BitVec.extractLsb_toNat] at this
    have hp := desc.paddress.address.isLt
    have hg := GIC_BASE.isLt
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega), Nat.mod_eq_of_lt (by omega)]
        at this
    exact this
  split
  · rename_i hc
    exfalso; apply hU
    simp only [beq_iff_eq] at hc
    have := congrArg BitVec.toNat hc
    simp [Sail.BitVec.extractLsb, ZeroExtend1, Sail.BitVec.castWidth, Sail.Int.toNatChecked,
      Sail.BitVec.zeroExtend, BitVec.extractLsb_toNat] at this
    have hp := desc.paddress.address.isLt
    have hg := UART_BASE.isLt
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega), Nat.mod_eq_of_lt (by omega)]
        at this
    exact this
  clear hG hU
  have e : ∀ i, (s.mem.get? (desc.paddress.address.toNat + i)) =
      ({ s with events := s.events.push (.memRead desc.paddress.address.toNat 8
            ((some desc.vaddress).map (·.toNat)) (AccessDescriptor_to_Access_kind acc) false) } :
                State).mem.get?
        (desc.paddress.address.toNat + i) := fun _ => rfl
  have r := readBytes8_ok (s :=
      { s with events := s.events.push (.memRead desc.paddress.address.toNat 8
            ((some desc.vaddress).map (·.toNat)) (AccessDescriptor_to_Access_kind acc) false) })
    h0 h1 h2 h3 h4 h5 h6 h7
  simp only [ConcurrencyInterfaceV1.sail_mem_read, PreSail.sail_mem_read, PreSail.logEvent,
      read_request,
    bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure,
        EStateM.pure]
  rw [r]
  rfl
end IsaWitness.Std.Translate.Proof
