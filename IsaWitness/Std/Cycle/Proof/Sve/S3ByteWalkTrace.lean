module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveWalkAddress
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveSingleTrace
public import IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Cycle.Proof.S3TypedWalkTrace
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
public import IsaWitness.Std.Cycle.Proof.S3TypedMem
public import IsaWitness.Std.Cycle.Proof.S3WBMap
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedSingleTrace
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemBounds
public import IsaWitness.Std.UserView.Leak.Internal.Leak.WBMapTranslate
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Arch.Translate.Defs.L2.Loop

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak.Sve
set_option autoImplicit false

private theorem quiet {es : List Event} (he : ∀ e ∈ es, WalkEventV3 e)
    (off : ∀ e ∈ es, ∀ pa n va k tag, e = .memRead pa n va k tag → pa >>> 16 ≠ GIC_BASE.toNat) :
    dataVATraceV3 es = [] := by
  induction es with
  | nil => exact dataVATraceV3_nil
  | cons e es ih =>
    have h : dataVATraceV3 [e] = [] := by
      rcases he e List.mem_cons_self with g | h
      · cases e with
        | memRead pa n va k tag => exact (off _ List.mem_cons_self pa n va k tag rfl g).elim
        | _ => cases g
      · exact h
    change dataVATraceV3 ([e] ++ es) = []
    rw [dataVATraceV3_append, h, List.nil_append]
    exact ih (fun x hx => he x (List.mem_cons_of_mem _ hx)) (fun x hx => off x (List.mem_cons_of_mem _ hx))

/-- The descriptor reads, including the optional update read, are backed.
The actual successful translation is WB and its base PA is ordinary RAM. -/
public theorem walk_trace {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (hs : InScopeV2 s va acc c)
    (kind : DataKind acc.acctype) (hd : acc.read = true ∨ acc.write = true)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s) (wb : WBMap sX) (ctrl :
      (Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false) ∧
      Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (aligned : Bool) (u m : State) (ad : AddressDescriptor) (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (hrun : AArch64_TranslateAddress va acc aligned 1 u = .ok ad m) (hf : IsFault ad = false) :
    EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
    NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false := by
  have nf : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases kind with k | k | k <;> rw [k] <;> rfl
  have hmem : memOf u = memOf s := by unfold memOf; rw [hm]
  have hu := inScope_same_regs_memV2 hs hr hm
  obtain ⟨ad', m', he, alt, halt, evs, hag, hclass, hframe, hlog, _⟩ :=
    translateAddress_with_classV2 hu hu.kind aligned 1
  rw [hrun] at he
  cases he
  have hts := Rel2.tscope_of_regs_eq ctrl hr
  obtain ⟨hp, hng⟩ := translateAddress_walkEventV3 va acc aligned 1 hs.el0 u m ad
    hts.1.1 hts.1.2 hts.2.1 hts.2.2.1 hts.2.2.2 hrun
  have hev : eventDelta u m = evs := by
    apply eventDelta_of_append
    have eq := hframe.2.2.1
    have hnf : (acc.acctype == AccessType.AccessType_IFETCH) = false := nf
    unfold leafBase at eq
    split at eq
    · simpa only [regsAt, hnf, Bool.false_eq_true, ↓reduceIte] using eq
    · exact eq
  rw [hmem] at halt hlog
  refine ⟨hp, quiet hng ?_, ?_⟩
  · rw [hev]
    rintro _ h pa n v k tag rfl
    have hd := TypedMem.read_in_walk halt hlog h
    have hb := takenInv_walkBacked ram (takenInv_of_execInvW inv) hs.cfg
      (inv.1.1.2.2.2.2.1 va) (nf) pa hd 0 (by decide)
    exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hb.2).1
  · have ho := hag.2
    cases hx : alt.outcome with
    | fault k l =>
      rw [hx] at ho
      have hc : ad.fault.statuscode = k.code := ho.1
      unfold IsFault at hf
      rw [hc] at hf
      cases k <;> contradiction
    | ok pa a ng gp =>
      rw [hx] at ho hclass
      obtain ⟨hn, hw⟩ := wbMap_of_execInvW wb inv va c hs.cfg _ (nf)
        hd alt halt pa a ng gp hx
      refine ⟨(normalWB_iff_mair (hclass hn)).mpr hw, ?_⟩
      have heq : ad.paddress.address.toNat = pa := ho.2.1
      rw [heq]
      have hq : Mem.Store.inQuantity16 va 1 :=
        Mem.Store.inQuantity16_of_aligned (Or.inl rfl) (by rw [Mem.Store.isAligned, Nat.mod_one]; rfl)
      exact (quantityBacked_of_execInvW ram inv hs.cfg nf (Or.inl rfl) hq alt halt pa a ng gp hx).1 0 (by decide)

end IsaWitness.Std.Leak.Sve
