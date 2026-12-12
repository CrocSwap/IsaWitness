/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.DcContracts
public import IsaWitness.Std.Cycle.Proof.DcVa.Zva
public import IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
public import IsaWitness.Std.Cycle.Proof.FormErrorProjection
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal

/-! # The DC / IC translation contract in the census shape (SysInstrErrors item 6a)

`DcTranslateOutcomeP`: every DC / IC / DC ZVA translation from a strong call state is `.ok` and keeps the
registers; a non-faulting descriptor keeps `ExecInvW`, a faulting one has the translation-fault shape and is not a
fetch. With `abort_projection_terminal` the data abort that follows a fault is a taken exception satisfying
`TakenRegs sX` (`dcAbort_takenRegs`), so the translate-then-abort join holds at `ExecInvP` / projection /
`TakenRegs` (`g_dcTranslate_bind2P`). Closed from `GapCtx` (`dcTranslate_contractP`, `dcZeroTranslate_contractP`),
reusing `dcTranslateOutcome_cache` and `translateAddress_cache`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}

/-- Census-shape outcome of a DC / IC / DC ZVA translation run `r` from `u`: `.ok`, registers kept, the strong
invariant on a non-faulting descriptor, the translation-fault shape (not a fetch) on a faulting one. -/
@[expose] def DcTranslateOutcomeP (W : Footprint) (sX u : State)
    (r : EStateM.Result (Sail.Error exception) State AddressDescriptor) : Prop :=
  ∃ ad u', r = .ok ad u' ∧ u'.regs = u.regs ∧
    (IsFault ad = false → ExecInvW W sX u') ∧
    (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧
      (ad.fault.access.acctype == .AccessType_IFETCH) = false)

/-- The DC / IC contract in census shape. -/
@[expose] def DcTranslateContractP (W : Footprint) (sX : State) : Prop :=
  (∀ (cr : CacheRecord) (va : BitVec 64) (size : Int) (u : State), ExecInvW W sX u →
    DcTranslateOutcomeP W sX u ((CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size) u)) ∧
  (∀ (cr : CacheRecord) (va : BitVec 64) (size : Int) (u : State), ExecInvW W sX u →
    DcTranslateOutcomeP W sX u ((CreateAccDescIC cr >>= fun acc => AArch64_TranslateAddress va acc true size) u))

/-- The DC ZVA contract in census shape. -/
@[expose] def DcZeroTranslateContractP (W : Footprint) (sX : State) : Prop :=
  ∀ (acc : AccessDescriptor) (va : BitVec 64) (size : Int) (u : State), ExecInvW W sX u → DcZeroDesc u.regs acc →
    DcTranslateOutcomeP W sX u (AArch64_TranslateAddress va acc true size u)

theorem dcTranslateOutcomeP_cache (step : StDcS1) (hs : ExecInvW W sX s)
    (I : DcScope s va acc c) (size : Int) :
    DcTranslateOutcomeP W sX s (AArch64_TranslateAddress va acc true size s) := by
  have h := dcTranslateOutcome_cache step hs I size
  obtain ⟨ad, u, hrun, _, _, _, _, frame, _, _⟩ := translateAddress_cache step I size
  rw [hrun] at h ⊢
  obtain ⟨ok, fault⟩ := h.1 ad u rfl
  exact ⟨ad, u, rfl, frame.1, ok, fun hf => let ⟨a, b, _⟩ := fault hf; ⟨a, b⟩⟩

theorem dcTranslateOutcomeP_bind (step : StDcS1) (hs : ExecInvW W sX s)
    (size : Int) {x : SailM AccessDescriptor} (hrun : x s = .ok acc t)
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags)
    (I : DcScope t va acc c) :
    DcTranslateOutcomeP W sX s ((x >>= fun a => AArch64_TranslateAddress va a true size) s) := by
  obtain ⟨ad, u, eq, regs, ok, fault⟩ := dcTranslateOutcomeP_cache step (execInvW_same hr hm ht hs) I size
  rw [IsaWitness.Std.Regime.bind_okS hrun]
  exact ⟨ad, u, eq, regs.trans hr, ok, fault⟩

theorem dcTranslate_contractP (step : StDcS1) (hC : GapCtx W sX) : DcTranslateContractP W sX := by
  constructor
  · intro cr va size u hu
    obtain ⟨acc,t,c,hrun,hr,hm,ht,hI,_,_⟩ := dcConstruct hC hu va cr .AccessType_DC (.inl rfl)
    exact dcTranslateOutcomeP_bind (x := CreateAccDescDC cr) step hu size hrun hr hm ht hI
  · intro cr va size u hu
    obtain ⟨acc,t,c,hrun,hr,hm,ht,hI,_,_⟩ := dcConstruct hC hu va cr .AccessType_IC (.inr rfl)
    exact dcTranslateOutcomeP_bind (x := CreateAccDescIC cr) step hu size hrun hr hm ht hI

theorem dcZeroTranslate_contractP (step : StDcS1) (hC : GapCtx W sX) : DcZeroTranslateContractP W sX := by
  intro acc va size u hu hd
  obtain ⟨c,hI,_⟩ := dcZero_scope hC hu va acc hd
  exact dcTranslateOutcomeP_cache step hu hI size

/-- The data abort after a faulting translation, from a census call state: a taken exception with
`TakenRegs sX` (epilogue-ready, projection of the instruction start). -/
theorem dcAbort_takenRegs {u u' : State} (hu : ExecInvP W sX u) (r : BitVec 64) (fault : FaultRecord)
    (shape : Exception.TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false) (hregs : u'.regs = u.regs) :
    ∃ final, AArch64_Abort r fault u' = .error (.User (.Error_ExceptionTaken ())) final ∧ TakenRegs sX final := by
  have hw := (execInv_iff.1 (execInvW_iff.1 hu.1).1).1
  obtain ⟨final, hab, ep, proj⟩ := abort_projection_terminal hw data u rfl r fault u' shape rfl hregs
  exact ⟨final, hab, fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hu)⟩⟩

/-- A state reached with the call state's registers and the strong invariant is a census state. -/
theorem execInvP_of_regs {u u' : State} (hu : ExecInvP W sX u) (hw : ExecInvW W sX u') (hregs : u'.regs = u.regs) :
    ExecInvP W sX u' :=
  ⟨hw, by rw [hregs]; exact hu.2⟩

end

end IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
open IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

/-- `g_dcTranslate_bind2` in the census shape: `DcTranslateContractP` at a DC descriptor, for any continuation `K`
of the translation. -/
theorem g_dcTranslate_bind2P {Is : State → Prop} {β : Type} (hc : DcTranslateContractP W sX)
    (cr : CacheRecord) (va : BitVec 64) (size : Int) {K : AddressDescriptor → SailM β}
    (hok : ∀ md, IsFault md = false →
      G (ExecInvP W sX) Is (fun v => projRegs v = projRegs sX) (TakenRegs sX) (K md))
    (hfault : ∀ md, IsFault md = true → ∃ (r : BitVec 64) (f : Unit → SailM β), K md = AArch64_Abort r md.fault >>= f) :
    G (ExecInvP W sX) Is (fun v => projRegs v = projRegs sX) (TakenRegs sX)
      (CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size >>= K) := by
  rw [show (CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size >>= K) =
    ((CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size) >>= K) from (bind_assoc _ _ _).symm]
  intro u hu
  obtain ⟨ad, u', hrun, hregs, hok', hf⟩ := hc.1 cr va size u hu.1
  show RunOK2 Is (fun v => projRegs v = projRegs sX) (TakenRegs sX)
    (EStateM.bind (CreateAccDescDC cr >>= fun acc => AArch64_TranslateAddress va acc true size) K u)
  simp only [EStateM.bind, hrun]
  cases hF : IsFault ad
  · exact hok ad hF u' (execInvP_of_regs hu (hok' hF) hregs)
  · obtain ⟨shape, data⟩ := hf hF
    obtain ⟨r, f, hK⟩ := hfault ad hF
    obtain ⟨final, hab, hdone⟩ := dcAbort_takenRegs hu r ad.fault shape data hregs
    rw [hK]
    show RunOK2 Is (fun v => projRegs v = projRegs sX) (TakenRegs sX) (EStateM.bind (AArch64_Abort r ad.fault) _ u')
    simp only [EStateM.bind, hab]
    exact (runOK2_user (.Error_ExceptionTaken ()) final).2
      ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using hdone⟩

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
