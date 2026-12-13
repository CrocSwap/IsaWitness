/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySegment
public import IsaWitness.ModelIface.Arch.Exception.Internal.ReadsExist
public import IsaWitness.ModelIface.Arch.Exception.Internal.SpsrValues
public import IsaWitness.ModelIface.Arch.Exception.Internal.FieldReads

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 assembly: along an observed entry some `q` satisfies `EntryQ.Reads`, given the PC read
(`PcRead`, the
BranchAddr transport, pending a choice-free read congruence for `EffectiveTBI`). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

omit hMF in
/-- The PC clause of `EntryQ.Reads`, for any `q` whose VBAR and lower-level width are the model's.
  -/
def PcRead (el : BitVec 2) (off : Int) (s : State) : Prop :=
  ∀ q : EntryQ, QueryD (VBAR_read el) s q.vbar →
    (s.regs.PSTATE.EL.toNat < el.toNat → QueryD (lowerUsing32 el) s q.lower32) →
    ∃ pc, QueryD (AArch64_BranchAddr (vectorAddr q el s.regs.PSTATE off) el) (entryView el s) pc

theorem takeException_reads_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State)
    (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) (hpc : PcRead el off s) :
    ∃ q : EntryQ, q.Reads el rec off s := by
  obtain ⟨psr, nv, bti, -, -, hpsr, hnv, hbti, -, -⟩ := takeException_savedStatus_of_segment el rec
      ret off s hc hq e t h
  obtain ⟨pan, hpan⟩ := q_pan s
  obtain ⟨uao, huao⟩ := q_uao s
  obtain ⟨ssbs, hssbs⟩ := q_ssbs s
  obtain ⟨mte, hmte⟩ := q_mte s
  obtain ⟨gcs, hgcs⟩ := q_gcs s
  obtain ⟨sctlr, hsctlr⟩ := q_sctlr el s hc.el_ne0
  obtain ⟨vbar, hvbar⟩ := q_vbar_of_segment el rec ret off s hc hq e t h
  have hnv2 : Query (HaveNV2Ext ()) s (featureAt s.regs .FEAT_NV2) := by
    unfold Query; simp [HaveNV2Ext, isFeatureImplemented_run]
  obtain ⟨-, hlo, hexl, ⟨nmi, hnmi⟩, ⟨panSet, hpanSet⟩⟩ :=
    takeException_fieldReads_of_segment el rec ret off s hc hq e t h
  have hlo' : ∃ b, s.regs.PSTATE.EL.toNat < el.toNat → QueryD (lowerUsing32 el) s b := by
    by_cases hl : s.regs.PSTATE.EL.toNat < el.toNat
    · obtain ⟨b, hb⟩ := hlo hl; exact ⟨b, fun _ => hb⟩
    · exact ⟨false, fun h' => absurd h' hl⟩
  obtain ⟨lower32, hlower⟩ := hlo'
  have hex' : ∃ b, gcs = true → s.regs.PSTATE.EL = el → QueryD (GetCurrentEXLOCKEN ()) s b := by
    by_cases hg : gcs = true ∧ s.regs.PSTATE.EL = el
    · obtain ⟨b, hb⟩ := hexl (hg.1 ▸ hgcs) hg.2; exact ⟨b, fun _ _ => hb⟩
    · exact ⟨false, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  obtain ⟨exlocken, hexlocken⟩ := hex'
  have hec' : ∃ v : Int × BitVec 1, reports rec = true →
      QueryD (AArch64_ExceptionClass (entryExc el rec (featureAt s.regs .FEAT_NV2)).exceptype el) s
          v := by
    by_cases hr : reports rec = true
    · obtain ⟨v, hv⟩ := q_ec_of_segment el rec ret off s hc hq e t h hr; exact ⟨v, fun _ => hv⟩
    · exact ⟨(0, 0#1), fun h' => absurd h' hr⟩
  obtain ⟨⟨ec, il⟩, hecil⟩ := hec'
  let q0 : EntryQ := ⟨psr, nv, bti, pan, uao, ssbs, mte, nmi, gcs, exlocken, lower32, panSet, sctlr,
      vbar, 0#64,
    ec, il, featureAt s.regs .FEAT_NV2⟩
  obtain ⟨pc, hpcq⟩ := hpc q0 hvbar hlower
  exact ⟨⟨psr, nv, bti, pan, uao, ssbs, mte, nmi, gcs, exlocken, lower32, panSet, sctlr, vbar, pc,
    ec, il, featureAt s.regs .FEAT_NV2⟩, hpsr, hbti, hpan, huao, hssbs, hmte, hgcs, hsctlr, hvbar,
        hnv2, hecil, hpcq, hnv,
    hlower, hexlocken, hnmi, hpanSet⟩

theorem takeException_reads (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s
    : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) (hpc : PcRead el off s) :
    ∃ q : EntryQ, q.Reads el rec off s :=
  takeException_reads_of_segment el rec ret off s (hc.iesb) hq e t
    (takeException_seg2 el rec ret off s hc e t h) hpc

end IsaWitness.Std.Exception
