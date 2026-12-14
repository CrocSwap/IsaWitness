/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6ReadMap
public import IsaWitness.ModelIface.Arch.Export.L6WalkWB
public import IsaWitness.ModelIface.Step.Export.L6WalkQuiet
public import IsaWitness.Cycle.Export.L6MemFetchP2

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false


open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.L6.L3A
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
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
      have hr := (asf.walkUpdateIsFlags c m ac va alt u ha he).2.1
      rw [he] at hu
      change (false, pa, n) ∈ [(false, u.addr, 8), (true, u.addr, 8)] at hu
      rcases List.mem_cons.mp hu with h0 | h1
      · have e : pa = u.addr := (Prod.mk.inj (Prod.mk.inj h0).2).1
        exact e.symm ▸ hr
      · cases List.mem_singleton.mp h1


variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

/-- The descriptor reads, including the optional update read, are backed.
The actual successful translation is WB and its base PA is ordinary RAM. -/
theorem Access.walkTraceV3 {W : Footprint} {sX s : State} {va : BitVec 64}
    {size : Nat} {acc : AccessDescriptor} {write : Bool} (ha : Access va size acc write)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s) (wb : WBMap sX) (ctrl :
      (Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false) ∧
      Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
      _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (aligned : Bool) (u m : State) (ad : AddressDescriptor) (hr : u.regs = s.regs) (hm : u.mem =
        s.mem)
    (hrun : AArch64_TranslateAddress va acc aligned size u = .ok ad m) (hf : IsFault ad = false) :
    EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
    NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false := by
  obtain ⟨c, hs⟩ := inScope_of_execInvW' ram inv va acc ha.el0 ha.release.2.1 ha.release.1
    ha.release.2.2
  have hmem : memOf u = memOf s := by unfold memOf; rw [hm]
  have hu : InScope u va acc c :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem hs hr hm
  have nf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by
    rcases ha.release.1 with h | h <;> rw [h] <;> rfl
  have hd : acc.read = true ∨ acc.write = true := by
    cases write
    · exact .inl ha.direction
    · exact .inr ha.direction
  have mapped := wbMap_of_execInvW wb inv va c hs.cfg (accessOf acc aligned) nf hd
  rw [← hmem] at mapped
  obtain ⟨alt, halt, evs, frame, hlog, normal, a, ng, gp, ok⟩ :=
    Translate.Proof.L6.walkAddressWB hu nf hrun hf mapped
  obtain ⟨hp, hng⟩ := walkEventsOfRegs (s := s) ctrl hr ha.el0 (size := size) hrun
  rw [hmem] at halt hlog
  refine ⟨hp, Sve.quiet hng ?_, normal, ?_⟩
  · rw [eventDelta_of_append frame]
    rintro _ h pa n v k tag rfl
    have he := read_in_walk halt hlog h
    have hb := takenInv_walkBacked' ram inv.1.1.2.2.2.2.2 hs.cfg
      (inv.1.1.2.2.2.2.1 va) nf pa he 0 (by decide)
    exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hb.2).1
  · have hb := takenInv_pageBacked' ram inv.1.1.2.2.2.2.2 hs.cfg
      (inv.1.1.2.2.2.2.1 va) nf halt ok (n := 1) (by omega)
    exact hb.1 0 (by decide)

/-- Both walk traces follow from the same successful descriptor log. -/
theorem readWalkFacts : ReadWalkOpen where
  walkV3 := Access.walkTraceV3
  walkV2 := by
    intro W sX s va size acc write ha ram inv wb ctrl aligned u m ad hr hm hrun hf
    obtain ⟨hp, hq, rest⟩ := ha.walkTraceV3 ram inv wb ctrl aligned u m ad hr hm hrun hf
    exact ⟨hp, quietV2_of_quietV3 hq, rest⟩

theorem ReadSingleOpen.toReadTraceOpen (o : ReadSingleOpen) : ReadTraceOpen :=
  ⟨readWalkFacts, o⟩

end IsaWitness.Std.Leak.TypedMem
