module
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
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

private theorem read_in_walk {c : Cfg} {m : PhysMem} {ac : Translate.Access} {va : BitVec 64}
    {alt : Alt} (ha : alt ∈ (translate c m ac va).alts)
    {events : List Event} (hlog : memAccesses events = accessesOf (translate c m ac va) alt.update)
    {pa n : Nat} {v k tag} (h : Event.memRead pa n v k tag ∈ events) :
    pa ∈ (translate c m ac va).reads := by
  have hm : (false, pa, n) ∈ memAccesses events :=
    List.mem_filterMap.mpr ⟨_, h, rfl⟩
  rw [hlog, accessesOf.eq_def, List.mem_append] at hm
  rcases hm with hr | hu
  · obtain ⟨x, hx, he⟩ := List.mem_map.mp hr
    have hxp : x = pa := (Prod.mk.inj (Prod.mk.inj he).2).1
    exact hxp ▸ hx
  · cases he : alt.update with
    | none => rw [he] at hu; cases hu
    | some u =>
      have hr := (ArchFacts.walkUpdateIsFlags c m ac va alt u ha he).2.1
      rw [he] at hu
      change (false, pa, n) ∈ [(false, u.addr, 8), (true, u.addr, 8)] at hu
      rcases List.mem_cons.mp hu with h0 | h1
      · have e : pa = u.addr := (Prod.mk.inj (Prod.mk.inj h0).2).1
        exact e.symm ▸ hr
      · cases List.mem_singleton.mp h1

/-- The descriptor reads, including the optional update read, are backed.
The actual successful translation is WB and its base PA is ordinary RAM. -/
public theorem Access.walk_trace {W : Footprint} {sX s : State} {va : BitVec 64}
    {size : Nat} {acc : AccessDescriptor} {write : Bool} (ha : Access va size acc write)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s) (wb : WBMap sX) (ctrl :
      (Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false) ∧
      Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (aligned : Bool) (u m : State) (ad : AddressDescriptor) (hr : u.regs = s.regs) (hm : u.mem = s.mem)
    (hrun : AArch64_TranslateAddress va acc aligned size u = .ok ad m) (hf : IsFault ad = false) :
    EventsPrefix u m ∧ dataVATraceV2 (eventDelta u m) = [] ∧
    NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false := by
  obtain ⟨c, hs⟩ := ha.scope ram inv
  have hmem : memOf u = memOf s := by unfold memOf; rw [hm]
  have hu : InScope u va acc c := Mem.Store.inScope_transport hs hr (by rw [hmem])
    (fun x hx => by rw [hm]; exact hx)
  obtain ⟨ad', m', he, alt, halt, evs, hag, hclass, hframe, hlog, _⟩ :=
    translateAddress_with_classV2 hu.toV2 hu.toV2.kind aligned size
  rw [hrun] at he
  cases he
  have hts := Rel2.tscope_of_regs_eq ctrl hr
  obtain ⟨hp, hng⟩ := translateAddress_nonGicNonExplicit va acc aligned size ha.el0 u m ad
    hts.1.1 hts.1.2 hts.2.1 hts.2.2.1 hts.2.2.2 hrun
  have hev : eventDelta u m = evs := by
    apply eventDelta_of_append
    have eq := hframe.2.2.1
    have hnf : (acc.acctype == AccessType.AccessType_IFETCH) = false := ha.nonfetch aligned
    unfold leafBase at eq
    split at eq
    · simpa only [regsAt, hnf, Bool.false_eq_true, ↓reduceIte] using eq
    · exact eq
  rw [hmem] at halt hlog
  refine ⟨hp, (nonGicNonExplicit_to_dataVATraceV2_nil hng ?_).2.2, ?_⟩
  · rw [hev]
    rintro _ h pa n v k tag rfl
    have hd := read_in_walk halt hlog h
    have hb := takenInv_walkBacked ram (takenInv_of_execInvW inv) hs.cfg
      (inv.1.1.2.2.2.2.1 va) (ha.nonfetch aligned) pa hd 0 (by decide)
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
      have hd : acc.read = true ∨ acc.write = true := by
        cases write
        · exact .inl ha.direction
        · exact .inr ha.direction
      obtain ⟨hn, hw⟩ := wbMap_of_execInvW wb inv va c hs.cfg _ (ha.nonfetch aligned)
        hd alt halt pa a ng gp hx
      refine ⟨(normalWB_iff_mair (hclass hn)).mpr hw, ?_⟩
      have heq : ad.paddress.address.toNat = pa := ho.2.1
      rw [heq]
      exact (ha.backed ram inv hs.cfg halt hx).1 0 (size_bounds ha.width).1

end IsaWitness.Std.Leak.TypedMem
