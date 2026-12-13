module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Translate.Internal.S1Walk
public import IsaWitness.ModelIface.Arch.Translate.Internal.Wf

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

/-! # L4 value obligations: statements only

Each `St*` below is one model-vs-spec value fact the stage-1 walk environment (`WalkEnv`, `S1Env`)
needs, stated over
the common hypothesis bundle `L4Hyp`: `cfgAt` succeeded at `s` (as `CfgFacts`, with the walk
parameters `wp0` it
read), the run is from a state with `s`'s registers (`s0`), and the run's own walk parameters `w`
agree with `wp0`
on `wpProj`. They are independent: each is proved in its own module. -/

omit hMF in
/-- The common hypotheses of the L4 value obligations. -/
structure L4Hyp (s s0 : State) (va : BitVec 64) (c : Cfg) (wp0 w : S1TTWParams) : Prop where
  facts : CfgFacts s va c wp0
  regs : s.regs = s0.regs
  proj : wpProj w = wpProj wp0
  /-- `GetS1TTWParams` sets `disch := if d128 = 1 then TCR2.DisCHn else 0` (outside `wpProj`;
    discharged by wmm-1). -/
  disch : w.disch = 0#1
  /-- The machine executes at EL0 in AArch64 with no AArch32 Exception level above (from `InScope`,
    d2.6.1). -/
  exec : s0.regs.PSTATE.EL = EL0 ∧ s0.regs.PSTATE.nRW = 0#1 ∧ featureAt s0.regs .FEAT_AA64EL0 = true
      ∧
    (featureAt s0.regs .FEAT_AA32EL1 = false ∧ featureAt s0.regs .FEAT_AA32EL2 = false ∧
      featureAt s0.regs .FEAT_AA32EL3 = false)

/-- Block descriptors: the model's `BlockDescSupported` is the spec's `blockOK`. -/
@[expose] def StBlock : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  ∀ L : Nat, L ≤ 3 → RegsRuns (AArch64_BlockDescSupported 0#1 0#1 w.tgx L) s0 (· = c.blockOK L)

/-- Output-address range check. -/
@[expose] def StOOR : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  ∀ a : BitVec 56, RegsRuns (AArch64_OAOutOfRange a 0#1 w.ps w.tgx) s0 (· = c.oaOutOfRange a.toNat)

/-- Leaf output base. -/
@[expose] def StLeafBase : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  ∀ (d : BitVec 64) (L : Nat), (L = 3 ∨ c.blockOK L = true) → ∃ v, RegsVal (AArch64_LeafBase d 0#1
      0#1 w.tgx L) s0 v ∧
    v.toNat = c.leafBase L d.toNat

/-- MAIR attribute byte selected by `AttrIndx`. -/
@[expose] def StMAIR : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  ∀ i : Int, 0 ≤ i → i < 8 → ∃ v, RegsVal (AArch64_MAIRAttr i w.mair2 w.mair) s0 v ∧ v = mairByte
      w.mair i.toNat

/-- Contiguous bit of a leaf. -/
@[expose] def StContig : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  ∀ (d : BitVec 64) (L : Int), ∃ v, RegsVal (AArch64_ContiguousBit w.tgx 0#1 L d) s0 v ∧
    ∀ L' : Nat, L = (L' : Int) → (v == 1#1) = c.contiguous L' d.toNat

/-- A misprogrammed contiguous run (larger than the input range) faults iff the IMPDEF choice says
  so. -/
@[expose] def StContigFault : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  ∀ L : Nat, (L = 3 ∨ c.blockOK L = true) → (∃ d, c.contiguous L d = true) →
    RegsRuns (AArch64_ContiguousBitFaults 0#1 w.txsz w.tgx (L : Int)) s0
    (· = (decide (granuleBits c.tgx + stride c.tgx * (3 - L) + contiguousLog c.tgx L > c.iaBits) &&
            c.contigFault))

/-- nT blocks fault iff bit 16 is set and the implementation's BBM level makes nT fault. -/
@[expose] def StNT : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  ∀ d : BitVec 64, RegsRuns (AArch64_BlocknTFaults 0#1 d) s0 (· = (d.getLsbD 16 && c.nTFault))

/-- The initial walk state: start level, start table base, non-secure, no hierarchical restrictions
  yet. -/
@[expose] def StInit : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  RegsRuns (AArch64_S1InitialTTWState w va c.regime SecurityState.SS_NonSecure) s0 (fun st =>
    st.level = (c.startLevel : Int) ∧ st.baseaddress.address.toNat = c.tableBase0 ∧
    st.baseaddress.paspace = PASpace.PAS_NonSecure ∧ st.disch = 0#1 ∧
    st.permissions.ap_table = 0#2 ∧ st.permissions.pxn_table = 0#1 ∧
    st.permissions.uxn_table = 0#1)

/-- The start-level descriptor address. -/
@[expose] def StSL : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  ∀ (acc : Access), c.vaOutOfRange acc va = false →
  ∀ st : TTWState, st.level = (c.startLevel : Int) → st.baseaddress.address.toNat = c.tableBase0 →
    RegsRuns (AArch64_S1SLTTEntryAddress st.level w va st.baseaddress) s0
      (fun a => a.address.toNat = c.descAddr c.startLevel c.tableBase0 va)

/-- The output address of a leaf. -/
@[expose] def StOA : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  ∀ (L : Nat) (d : BitVec 64) (ns : TTWState), (L = 3 ∨ c.blockOK L = true) → ns.level = (L : Int) →
    ns.baseaddress.address.toNat = c.leafBase L d.toNat → (ns.contiguous == 1#1) = c.contiguous L
        d.toNat →
    RegsRuns (StageOA va 0#1 w.tgx ns) s0 (fun oa =>
        oa.address.toNat = c.outputAddr L (c.leafBase L d.toNat) d.toNat va)

/-- The register-only queries and frames of the walk. -/
@[expose] def StFrames : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  RegsRuns (AArch64_S1EPD c.regime va) s0 (· = BitVec.ofBool c.epd) ∧
  RegsFrameOk (AArch64_TTWalkMECID w.emec c.regime SecurityState.SS_NonSecure) s0 ∧
  RegsRuns (AArch64_S1DCacheEnabled c.regime) s0 (fun _ => True) ∧
  RegsFrameOk (NormalNCMemAttr ()) s0 ∧
  (∀ d : BitVec 64, RegsVal (AArch64_S1AMECFault w PASpace.PAS_NonSecure c.regime d) s0 false) ∧
  (∃ v, RegsVal (Have56BitPAExt ()) s0 v) ∧
  RegsVal (Have52BitPAExt ()) s0 c.lpa ∧
  (∀ t : State, t.regs = s0.regs → HaveRME () t = .ok false t) ∧
  HasUnprivileged c.regime = true

/-- The walk's descriptor-read access descriptor is built without error (`NewAccDesc` runs
`SecurityStateAtEL` and
the MPAM label generation `GenMPAMcurEL`). -/
@[expose] def StAccTTW : Prop := ∀ s s0 va c wp0 w, L4Hyp s s0 va c wp0 w →
  ∀ (tl : Bool) (vr : VARange) (acc : AccessDescriptor), RegsFrameOk (CreateAccDescS1TTW tl vr acc)
      s0

/-- `GetS1TTWParams` (v1 regimes) leaves `disch = 0` whenever `d128 = 0`: its last step is
`disch := if walkparams.d128 == 1 then TCR2_ELx.DisCHn else 0`. Discharges `L4Hyp.disch`. -/
@[expose] def StDisch : Prop := ∀ (r : Regime), isV1Regime r = true → ∀ va : BitVec 64,
  OkAll (AArch64_GetS1TTWParams r SecurityState.SS_NonSecure va) (fun w =>
      w.d128 = 0#1 → w.disch = 0#1)

end IsaWitness.Std.Translate.Proof
