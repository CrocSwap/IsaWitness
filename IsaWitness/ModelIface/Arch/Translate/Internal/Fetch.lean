module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Translate.Internal.Endian

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-- FetchDescriptor without RME: one physical read (given as `hp`); the fault record passes through
unchanged and the
value is the read bytes, byte-reversed for big-endian walks. Two oracle draws (labels 1244, 1245)
only advance
`choiceOcc`. -/
theorem fetchDescriptor_ok (ee : BitVec 1) (wa : AddressDescriptor) (wacc : AccessDescriptor) (f :
    FaultRecord)
    (ti : TranslationInfo) (s : State) (d : BitVec 64) (ev : Event)
    (hrme : ∀ t : State, t.regs = s.regs → HaveRME () t = .ok false t)
    (hp : ∀ t : State, t.regs = s.regs → t.mem = s.mem →
      PhysMemRead wa 8 wacc (some ti) t = .ok (CreatePhysMemRetStatus Fault.Fault_None, d)
        { t with events := t.events.push ev }) :
    ∃ s', FetchDescriptor ee wa wacc f 64 ti s = .ok (f, if ee == 1#1 then reverse_endianness d else
        d) s' ∧
      s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.events = s.events.push ev ∧ s'.choiceState =
          s.choiceState ∧
      s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput ∧ s'.tags = s.tags := by
  unfold FetchDescriptor
  simp only [SailME.run, ExceptT.run, ExceptT.mk, ExceptT.lift, ExceptT.bindCont, bind,
      EStateM.bind, ExceptT.bind,
    liftM, monadLift, MonadLift.monadLift, assert, PreSail.assert, Nat.reduceBEq, Bool.or_true,
        Bool.true_or,
    ite_true, pure, EStateM.pure, ExceptT.pure, Functor.map, EStateM.map, ExceptT.map]
  simp only [PreSail.PreSailME.run, Bind.bind, ExceptT.run, EStateM.bind, EStateM.map, EStateM.pure,
    ExceptT.bindCont]
  simp only [PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, EStateM.bind,
      EStateM.map,
    EStateM.pure, ExceptT.bindCont, undefined_bitvector_at, PreSail.undefined_bitvector_at,
        PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, Pure.pure, pure, Bool.false_eq_true,
    ite_false]
  simp (disch := rfl) only [hrme]
  simp only [Bool.false_eq_true, ite_false, EStateM.bind, EStateM.map, EStateM.pure,
      ExceptT.bindCont,
    EStateM.modifyGet, (Quiet.physMemRetStatus _).eq]
  have hp' : ∀ t : State, t.regs = s.regs → t.mem = s.mem →
      PhysMemRead wa (Int.toNatChecked (((64 : Nat) : Int).ediv 8)) wacc (some ti) t =
        .ok (CreatePhysMemRetStatus Fault.Fault_None, d) { t with events := t.events.push ev } := hp
  simp (disch := rfl) only [hp']
  simp only [EStateM.pure, EStateM.bind, EStateM.map, ExceptT.bindCont, IsFault__2,
      CreatePhysMemRetStatus,
    IsFault__1, Bool.false_eq_true, ite_false, bne_self_eq_false]
  exact ⟨_, rfl, by simp⟩

/-- L3 read step: a walk's descriptor fetch, without RME, from 8 present bytes outside the MMIO
pages, returns the
spec's `readDesc` in the walk's endianness, logs one `memRead`, and leaves the fault record
unchanged. -/
theorem fetchDescriptor_mem (ee : BitVec 1) (wa : AddressDescriptor) (wacc : AccessDescriptor) (f :
    FaultRecord)
    (ti : TranslationInfo) (s : State) {b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8}
    (hrme : ∀ t : State, t.regs = s.regs → HaveRME () t = .ok false t)
    (hG : wa.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat)
    (hU : wa.paddress.address.toNat >>> 16 ≠ UART_BASE.toNat)
    (h0 : s.mem.get? wa.paddress.address.toNat = some b0)
    (h1 : s.mem.get? (wa.paddress.address.toNat + 1) = some b1)
    (h2 : s.mem.get? (wa.paddress.address.toNat + 2) = some b2)
    (h3 : s.mem.get? (wa.paddress.address.toNat + 3) = some b3)
    (h4 : s.mem.get? (wa.paddress.address.toNat + 4) = some b4)
    (h5 : s.mem.get? (wa.paddress.address.toNat + 5) = some b5)
    (h6 : s.mem.get? (wa.paddress.address.toNat + 6) = some b6)
    (h7 : s.mem.get? (wa.paddress.address.toNat + 7) = some b7) :
    ∃ s', FetchDescriptor ee wa wacc f 64 ti s =
        .ok (f, readDesc (memOf s) (ee == 1#1) wa.paddress.address.toNat) s' ∧
      s'.regs = s.regs ∧ s'.mem = s.mem ∧
      s'.events = s.events.push (.memRead wa.paddress.address.toNat 8 ((some wa.vaddress).map
          (·.toNat))
        (AccessDescriptor_to_Access_kind wacc) false) ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput ∧
      s'.tags = s.tags := by
  obtain ⟨s', hr, hf⟩ := fetchDescriptor_ok ee wa wacc f ti s (readDesc (memOf s) false
      wa.paddress.address.toNat)
    _ hrme (fun t _ hm => by
      have r := physMemRead8_ok (s := t) wa wacc (some ti) hG hU (hm ▸ h0) (hm ▸ h1) (hm ▸ h2) (hm ▸
          h3)
        (hm ▸ h4) (hm ▸ h5) (hm ▸ h6) (hm ▸ h7)
      have : memOf t = memOf s := by unfold memOf; rw [hm]
      rw [this] at r
      exact r)
  refine ⟨s', ?_, hf⟩
  rw [hr]
  cases h : (ee == 1#1)
  · rfl
  · simp only [ite_true, reverse_readDesc]
end IsaWitness.Std.Translate.Proof
