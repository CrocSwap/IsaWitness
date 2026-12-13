module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.TabPerms
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.Block
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.ContigFault
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.Contig
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.Init
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.LeafBase
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.MAIR
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.NT
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.OA
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.OOR
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.SL
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4.AccTTWOk

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-! # L4 assembly: the stage-1 walk environment from `cfgAt` -/

variable {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}

/-- The run's walk parameters have the zero feature fields `cfgAt` required of the ones it read. -/
theorem L4Hyp.zero (H : L4Hyp s s0 va c wp0 w) :
    w.d128 = 0#1 ∧ w.ds = 0#1 ∧ w.pie = 0#1 ∧ w.aie = 0#1 ∧ w.mtx = 0#1 ∧ w.haft = 0#1 ∧ w.pnch =
        0#1 := by
  have hz := H.facts.zero
  have hp := H.proj
  simp only [wpProj, Prod.mk.injEq] at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hz
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, p1, p2, p3, p4, p5, p6, p7⟩ := hp
  exact ⟨p1 ▸ h1, p2 ▸ h2, p3 ▸ h3, p4 ▸ h4, p5 ▸ h5, p6 ▸ h6, p7 ▸ h7⟩

/-- The run's walk parameters agree with the configuration on the fields the walk reads directly. -/
theorem L4Hyp.fields (H : L4Hyp s s0 va c wp0 w) :
    w.tgx = c.tgx ∧ c.hpd = (w.hpd == 1#1) ∧ c.ee = (w.ee == 1#1) ∧ c.ha = (w.ha == 1#1) := by
  have hf := H.facts
  have hp := H.proj
  simp only [wpProj, Prod.mk.injEq] at hp
  obtain ⟨ptgx, -, -, -, -, phpd, pha, -, -, pee, -⟩ := hp
  exact ⟨ptgx.trans hf.tgx.symm, by rw [hf.hpd, phpd], by rw [hf.ee, pee], by rw [hf.ha, pha]⟩

theorem beq0_not_beq1 (x : BitVec 1) : (x == 0#1) = !(x == 1#1) := by revert x; decide

omit hMF in
/-- The stage-1 walk environment of a run whose parameters are `w`, given the attribute and
output-permission
contracts (`MA`, `OP`). -/
noncomputable def mkWalkEnv (H : L4Hyp s s0 va c wp0 w)
    (MA : BitVec 8 → BitVec 2 → MemoryAttributes → Prop)
    (hdec : ∀ i : Int, 0 ≤ i → i < 8 → ∀ sh,
      RegsRuns (S1DecodeMemAttrs (mairByte w.mair i.toNat) sh true w) s0 (MA (mairByte w.mair
          i.toNat) sh))
    (OP : Permissions → BitVec 64 → Permissions → Prop)
    (hop : ∀ p d, RegsRuns (AArch64_S1ApplyOutputPerms p d c.regime w) s0 (OP p d))
    : WalkEnv c w c.regime s0 where
  d128 := H.zero.1
  ds := H.zero.2.1
  aie := H.zero.2.2.2.1
  pnch := H.zero.2.2.2.2.2.2
  haft := H.zero.2.2.2.2.2.1
  pie := H.zero.2.2.1
  tgx := H.fields.1
  hpd := by rw [H.fields.2.1, beq0_not_beq1]
  ee := H.fields.2.2.1.symm
  unp := (frames_ok _ _ _ _ _ _ H).2.2.2.2.2.2.2.2
  accTTW := accTTW_ok _ _ _ _ _ _ H
  rme := (frames_ok _ _ _ _ _ _ H).2.2.2.2.2.2.2.1
  el2 := fun h => by
    obtain ⟨e, he, hne⟩ := H.facts.el2
    have he' : e = false := by
      revert h hne; generalize c.regime = r; cases r <;> cases e <;> decide
    subst he'
    exact RegsRuns.ofEvalTo (EvalTo.ofDetH (el2Enabled_det s0) he H.regs)
  v56 := Classical.choose (frames_ok _ _ _ _ _ _ H).2.2.2.2.2.1
  v56Ok := Classical.choose_spec (frames_ok _ _ _ _ _ _ H).2.2.2.2.2.1
  lpa := (frames_ok _ _ _ _ _ _ H).2.2.2.2.2.2.1
  block := block_ok _ _ _ _ _ _ H
  oor := oor_ok _ _ _ _ _ _ H
  TP := tpRel
  tpOk := tp_ok H
  lbF := fun d L => if h : (L = 3 ∨ c.blockOK L = true) then
                      Classical.choose (leafBase_ok _ _ _ _ _ _ H d L h) else 0
  lbOk := fun d L h => by
    simp only [dif_pos h]; exact (Classical.choose_spec (leafBase_ok _ _ _ _ _ _ H d L h)).1
  lbVal := fun d L h => by
    simp only [dif_pos h]; exact (Classical.choose_spec (leafBase_ok _ _ _ _ _ _ H d L h)).2
  mairF := fun i => mairByte w.mair i.toNat
  mairOk := fun i h0 h8 => by
    obtain ⟨v, hv, rfl⟩ := mair_ok _ _ _ _ _ _ H i h0 h8; exact hv
  MA := MA
  decOk := hdec
  OP := OP
  opOk := hop
  cbF := fun d L => Classical.choose (contig_ok _ _ _ _ _ _ H d L)
  cbOk := fun d L => (Classical.choose_spec (contig_ok _ _ _ _ _ _ H d L)).1

/-- The walk's register-only stage-1 facts, for an access descriptor of the non-secure state and a
  VA in range. -/
theorem mkS1Env (H : L4Hyp s s0 va c wp0 w)
    (MA : BitVec 8 → BitVec 2 → MemoryAttributes → Prop)
    (hdec : ∀ i : Int, 0 ≤ i → i < 8 → ∀ sh,
      RegsRuns (S1DecodeMemAttrs (mairByte w.mair i.toNat) sh true w) s0 (MA (mairByte w.mair
          i.toNat) sh))
    (OP : Permissions → BitVec 64 → Permissions → Prop)
    (hop : ∀ p d, RegsRuns (AArch64_S1ApplyOutputPerms p d c.regime w) s0 (OP p d))
    (accdesc : AccessDescriptor) (hss : accdesc.ss = SecurityState.SS_NonSecure)
    (hva : ∃ a, c.vaOutOfRange a va = false) :
    S1Env (mkWalkEnv H MA hdec OP hop) accdesc va permRel := by
  have F := frames_ok _ _ _ _ _ _ H
  refine ⟨?tlb, F.1, ?init, ?mec, F.2.2.1, F.2.2.2.1, ?sl, ?oa, ?cbv, contigFault_ok _ _ _ _ _ _ H,
    nt_ok _ _ _ _ _ _ H, F.2.2.2.2.1, ?ha⟩
  case tlb =>
    intro t ht
    have h := H.facts.tlb
    rw [H.regs] at h
    simp only [PreSail.readReg, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        Pure.pure,
      EStateM.pure, ht, h]
  case mec => rw [hss]; exact F.2.1
  case init =>
    rw [hss]
    intro t ht
    obtain ⟨v, u, h1, g, hl, hb, hp, hd, ha, hpx, hux⟩ := init_ok _ _ _ _ _ _ H t ht
    exact ⟨v, u, h1, g, hl, hb, hp, hd, permRel_init _ ha hux hpx⟩
  case sl =>
    intro st h1 h2
    obtain ⟨a, ha⟩ := hva
    exact sl_ok _ _ _ _ _ _ H a ha st h1 h2
  case oa =>
    intro L d ns hls
    refine oa_ok _ _ _ _ _ _ H L d ns hls.leaf hls.level hls.base ?_
    rw [hls.contiguous]
    exact (Classical.choose_spec (contig_ok _ _ _ _ _ _ H d (L : Int))).2 L rfl
  case cbv =>
    intro d L
    exact (Classical.choose_spec (contig_ok _ _ _ _ _ _ H d (L : Int))).2 L rfl
  case ha =>
    rw [H.fields.2.2.2, beq0_not_beq1]

end IsaWitness.Std.Translate.Proof
