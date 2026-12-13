/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Model

public section
noncomputable section

/-!
# The model's translation equals the specification (statement draft 2)

One theorem: under the scope hypotheses, `AArch64_TranslateAddress` (with its walk and its
descriptor
compare-and-swap loop) always returns, and its result and effect on the state are one of the spec's
allowed results:
* the returned descriptor agrees with that result on every field the model assigns (`Agrees`);
* registers are unchanged except `InGuardedPage` on an instruction fetch that reached a leaf
(`RegsAfter`);
* memory changes exactly by that result's leaf update, and the memory events appended are exactly
the spec's
  descriptor reads, then the update's read and write;
* the oracle's choice state, the cycle count and the output are unchanged. `choiceOcc` (the
per-label draw
  counters) is the only other state field that changes, and it is not claimed.

Every scope hypothesis is an existence statement about a model query evaluated at the starting state
(`runVal … s = some v`). So a hypothesis cannot hold because the query fails, and the configuration
`c` is the one
the model computes (`cfgAt`).

THIS FILE IS A STATEMENT. `TranslateEquiv` is posted for review as a `def … : Prop`; nothing here is
proved.
-/

namespace IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model

/-! ## The configuration a state selects -/

/-- The value a model computation returns from `s`, if it returns. -/
@[expose] noncomputable def runVal {α : Type} (m : SailM α) (s : State) : Option α :=
  match m s with
  | .ok a _ => some a
  | .error _ _ => none

/-- `some ()` iff the condition holds. -/
@[expose] def need (b : Bool) : Option Unit := if b then some () else none

@[expose] def isV1Regime : Regime → Bool
  | .Regime_EL20 => true
  | .Regime_EL10 => true
  | _ => false

@[expose] def isEL10 : Regime → Bool
  | .Regime_EL10 => true
  | _ => false

/-- Byte `i` of a `MAIR` value. -/
@[expose] def mairByte (mair : BitVec 64) (i : Nat) : BitVec 8 := BitVec.ofNat 8 (mair.toNat >>> (8
    * i))

/-- The granule a TCR TG0 / TG1 field encodes, or `none` for a reserved encoding. -/
@[expose] def decodeTG0 : BitVec 2 → Option TGx
  | 0#2 => some .TGx_4KB
  | 1#2 => some .TGx_64KB
  | 2#2 => some .TGx_16KB
  | _ => none

@[expose] def decodeTG1 : BitVec 2 → Option TGx
  | 2#2 => some .TGx_4KB
  | 3#2 => some .TGx_64KB
  | 1#2 => some .TGx_16KB
  | _ => none

/-- The v1 configuration for `va` in `s`, or `none` outside the v1 scope. Each field is the value
the model's own
query returns in `s`. Out of scope (`none`): regimes other than EL2&0 and EL1&0, stage 1 off, EL1&0
with EL2
enabled (stage 2), the model's TLB, RME, D128 / DS / PIE / AIE / MTX / HAFT / PnCH, stage-1
permission overlays,
TxSZ outside the model's [min, max] (clamped or faulting), reserved MAIR encodings (an oracle
choice), and a granule
field that is reserved or names a granule the implementation lacks (the model then decodes an
IMPLEMENTATION DEFINED
value and may fall back to an oracle draw). -/
@[expose] noncomputable def cfgAt (s : State) (va : BitVec 64) : Option Cfg := do
  let regime ← runVal (TranslationRegime EL0) s
  need (isV1Regime regime)
  let s1 ← runVal (AArch64_S1Enabled regime AccessType.AccessType_GPR) s
  need s1
  let el2 ← runVal (EL2Enabled ()) s
  need (!(isEL10 regime && el2))
  need (!Register.__tlb_enabled.get s.regs)
  let rme ← runVal (HaveRME ()) s
  need (!rme)
  let wp ← runVal (AArch64_GetS1TTWParams regime SecurityState.SS_NonSecure va) s
  need (wp.d128 == 0#1 && wp.ds == 0#1 && wp.pie == 0#1 && wp.aie == 0#1 && wp.mtx == 0#1 && wp.haft
      == 0#1 &&
    wp.pnch == 0#1)
  -- the selected TCR granule field is a valid encoding of an implemented granule (no oracle draw in
  -- its decode)
  let tcr := if isEL10 regime then Register.TCR_EL1.get s.regs else Register.TCR_EL2.get s.regs
  let tg ← if va.getLsbD 55 then
      decodeTG1 (if isEL10 regime then _get_TCR_EL1_Type_TG1 tcr else _get_TCR_EL2_Type_TG1 tcr)
    else decodeTG0 (if isEL10 regime then _get_TCR_EL1_Type_TG0 tcr else _get_TCR_EL2_Type_TG0 tcr)
  let hasTG ← runVal (AArch64_HaveS1TG tg) s
  need hasTG
  let poe0 ← runVal (AArch64_S1E0POEnabled regime 0#1) s
  let poe1 ← runVal (AArch64_S1E0POEnabled regime 1#1) s
  need (!poe0 && !poe1)
  let minTx ← runVal (AArch64_S1MinTxSZ regime wp.d128 wp.ds wp.tgx) s
  let maxTx ← runVal (AArch64_MaxTxSZ wp.tgx) s
  need (decide (minTx ≤ (wp.txsz.toNat : Int) ∧ (wp.txsz.toNat : Int) ≤ maxTx))
  need ((List.range 8).all fun i =>
    runVal (S1ConstrainUnpredictableRESMAIR (mairByte wp.mair i) true) s == some false)
  let epd ← runVal (AArch64_S1EPD regime va) s
  let ttbr ← runVal (AArch64_S1TTBR regime va) s
  let lpa ← runVal (Have52BitPAExt ()) s
  let pamax ← runVal (AArch64_PAMax ()) s
  let oa ← runVal (AArch64_PhysicalAddressSize wp.d128 wp.ps wp.tgx) s
  let dc ← runVal (AArch64_S1DCacheEnabled regime) s
  let ic ← runVal (AArch64_S1ICacheEnabled regime) s
  let contigFault ← runVal (__IMPDEF_boolean "Translation fault on misprogrammed contiguous bit") s
  -- whether a block descriptor with only nT (bit 16) set faults: the model's own check
  let nTFault ← runVal (AArch64_BlocknTFaults 0#1 (BitVec.ofNat 64 (1 <<< 16))) s
  pure { regime := regime, tgx := wp.tgx, txsz := wp.txsz.toNat, tbi := wp.tbi == 1#1, tbid :=
           wp.tbid == 1#1,
         epd := epd == 1#1, e0pd := wp.e0pd == 1#1, hpd := wp.hpd == 1#1, ha := wp.ha == 1#1, hd :=
             wp.hd == 1#1,
         wxn := wp.wxn == 1#1, ee := wp.ee == 1#1, oaBits := oa.toNat, lpa := lpa, ps52 := wp.ps ==
             6#3,
         paMax52 := decide (pamax ≥ 52), mair := wp.mair, ttbr := BitVec.setWidth 64 ttbr, dcache :=
             dc,
         icache := ic, contigFault := contigFault, nTFault := nTFault }

/-! ## Scope -/

/-- Physical memory as the walk reads it (bytes outside the model's memory are excluded by
  `InScope`). -/
@[expose] noncomputable def memOf (s : State) : PhysMem := fun a => s.mem.getD a 0

/-- The access a model access descriptor describes. -/
@[expose] def accessOf (acc : AccessDescriptor) (aligned : Bool) : Access :=
  { fetch := acc.acctype == AccessType.AccessType_IFETCH, read := acc.read, write := acc.write,
    aligned := aligned }

/-- The scope of v1, for an access `acc` to `va` in state `s` with configuration `c`. -/
structure InScope (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop where
  cfg : cfgAt s va = some c
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  /-- (d2.7) SIMD&FP data accesses (`AccessType_ASIMD`) are in scope: translation treats them as GPR
    data. -/
  kind : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_IFETCH ∨
    acc.acctype = AccessType.AccessType_ASIMD
  plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 =
      false ∧
    acc.tagaccess = false ∧ acc.a32lsmd = false
  s1on : runVal (AArch64_S1Enabled c.regime acc.acctype) s = some true
  /-- (d2.6, correction of the frozen d2.5 statement) The machine itself executes at EL0 in AArch64,
  in the access's
  security state. `acc.el` / `acc.ss` alone do not constrain PSTATE: with PSTATE.nRW = 1 the walk's
  `CreateAccDescS1TTW` fails the `GenMPAMatEL` UsingAArch32 assertion (ct-1's regression theorem
  `translateEquiv_d25_false`). -/
  execEL0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  /-- (d2.6.1) No Exception level above EL0 implements AArch32 (`Kit.noAArch32Above`, spelled out):
  with EL0 in
  AArch64 an AArch32 EL1 / EL2 / EL3 is an illegal configuration on which the walk's MPAM labelling
  and the regime
  queries assert. -/
  noA32 : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  curSS : runVal (CurrentSecurityState ()) s = some acc.ss
  /-- No profiling sample in flight (no SPE counter writes). -/
  noSPE : Register.SPESampleInFlight.get s.regs = false
  /-- Debug is quiet: the model's own guard in `AArch64_CheckDebug` (debug exceptions generated and
  `MDSCR_EL1.MDE = 1`, or halting) is false, so the watchpoint and breakpoint checks are never
  entered (they would
  lazily write the debug-configuration registers). At EL0 under an OS this is `MDE = 0`: no hardware
  breakpoint or
  watchpoint installed. These queries read registers that translation does not write (proof
  obligation: the
  same at the point `CheckDebug` runs). -/
  debugQuiet : (∃ g, runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) s = some false
  /-- Every descriptor the walk reads is in the model's memory and outside its MMIO pages (the GIC
  and UART
  pages, whose reads have side effects in this model; `GIC_BASE` and `UART_BASE` are 64 KiB page
  numbers). -/
  descMem : ∀ a ∈ (translate c (memOf s) (accessOf acc true) va).reads, ∀ i < 8,
    (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧ (a + i) >>> 16 ≠ UART_BASE.toNat

/-! ## Agreement -/

/-- The model's fault code for each spec fault. -/
@[expose] def FaultKind.code : FaultKind → Fault
  | .translation => .Fault_Translation
  | .addressSize => .Fault_AddressSize
  | .accessFlag => .Fault_AccessFlag
  | .permission => .Fault_Permission
  | .alignment => .Fault_Alignment

/-- The model's memory attributes agree with the spec's raw attributes on every field the model
assigns.
Without the override they are the model's own decode of the spec's `MAIR` byte and shareability
field: memory type,
tags, no-tag-access and XS, the Device type for Device memory, and the effective shareability
(except reserved
SH = 01 on cacheable Normal memory, an oracle choice). With the Normal Non-cacheable
override (`forceNC`) they are the override's fixed values, with XS from the decode. Inner and outer
cacheability
hints, and the Device type of Normal memory, are oracle draws and are not claimed. -/
@[expose] def AttrsAgree (s : State) (va : BitVec 64) (c : Cfg) (a : Attrs) (m : MemoryAttributes) :
    Prop :=
  ∃ wp d, runVal (AArch64_GetS1TTWParams c.regime SecurityState.SS_NonSecure va) s = some wp ∧
    runVal (S1DecodeMemAttrs a.mairByte (BitVec.ofNat 2 a.sh) true wp) s = some d ∧
    m.xs = d.xs ∧
    if a.forceNC then
      m.memtype = MemType.MemType_Normal ∧ m.shareability = Shareability.Shareability_OSH ∧
      m.tags = MemTagType.MemTag_Untagged ∧ m.notagaccess = false
    else
      m.memtype = d.memtype ∧ m.tags = d.tags ∧ m.notagaccess = d.notagaccess ∧
      -- the model's final shareability is `EffectiveShareability` (OSH for Device and Normal NC). A
      -- reserved SH = 01
      -- on other Normal memory is an oracle choice, so it is not claimed
      ((a.sh ≠ 1 ∨ d.memtype = MemType.MemType_Device ∨
          (d.inner.attrs = MemAttr_NC ∧ d.outer.attrs = MemAttr_NC)) →
        m.shareability = EffectiveShareability d) ∧
      (d.memtype = MemType.MemType_Device → m.device = d.device)

/-- The model's returned descriptor agrees with a spec outcome on the fields the model assigns
(field census:
`AddressDescriptor` on success assigns paddress, vaddress, memattrs, mecid, s1assured, tlbcontext;
on a fault only
fault and vaddress; `NoFault` sets `fault.access := accdesc`). `fault.write` is not assigned on this
path: read the
access kind from `fault.access`. -/
@[expose] def Agrees (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) (o : Outcome)
    (ad : AddressDescriptor) : Prop :=
  ad.vaddress = va ∧
  match o with
  | .ok pa a _ _ =>
    ad.fault.statuscode = Fault.Fault_None ∧ ad.paddress.address.toNat = pa ∧
    ad.paddress.paspace = PASpace.PAS_NonSecure ∧ AttrsAgree s va c a ad.memattrs
  | .fault k l => ad.fault.statuscode = k.code ∧ ad.fault.level = l ∧ ad.fault.access = acc

/-! ## Effects -/

/-- The memory accesses among a list of events: (is a write, physical address, size). -/
@[expose] def memAccesses (es : List Event) : List (Bool × Nat × Nat) :=
  es.filterMap fun
    | .memRead a n _ _ _ => some (false, a, n)
    | .memWrite a n _ _ _ _ => some (true, a, n)
    | _ => none

/-- The memory accesses of a result: each descriptor read, then the leaf update's read and write. -/
@[expose] def accessesOf (r : Result) (u : Option LeafUpdate) : List (Bool × Nat × Nat) :=
  r.reads.map (fun a => (false, a, 8)) ++
    match u with
    | none => []
    | some u => [(false, u.addr, 8), (true, u.addr, 8)]

/-- Memory after a leaf update (bytes in the walk's byte order). -/
@[expose] noncomputable def applyUpdate (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) :
    Option LeafUpdate → Std.ExtHashMap Nat (BitVec 8)
  | none => m
  | some u =>
    (List.range 8).foldl (fun m i =>
      let sh := 8 * (if ee then 7 - i else i)
      m.insert (u.addr + i) (BitVec.ofNat 8 (u.new.toNat >>> sh))) m

/-- The registers after translation. An instruction fetch whose walk reached a leaf records the
leaf's guarded-page
bit (GP, bit 50) in `InGuardedPage`: `AArch64_S1Translate` calls `SetInGuardedPage` right after the
walk, before
the alignment and permission checks, so this holds on success and on permission / alignment faults
alike. A walk
fault returns before that call. Nothing else changes. -/
@[expose] def RegsAfter (acc : AccessDescriptor) (r : Result) (s s' : State) : Prop :=
  if (accessOf acc true).fetch then
    match r.leaf with
    | some (_, _, d, _) => s'.regs = Register.InGuardedPage.set (d.getLsbD 50) s.regs
    | none => s'.regs = s.regs
  else s'.regs = s.regs

/-- THE EQUIVALENCE (statement). -/
@[expose] def TranslateEquiv : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) (c : Cfg),
    InScope s va acc c →
    let r := translate c (memOf s) (accessOf acc aligned) va
    match AArch64_TranslateAddress va acc aligned size s with
    | .ok ad s' =>
      ∃ alt ∈ r.alts,
        Agrees s va acc c alt.outcome ad ∧ RegsAfter acc r s s' ∧
        s'.mem = applyUpdate c.ee s.mem alt.update ∧
        memAccesses (s'.events.toList.drop s.events.size) = accessesOf r alt.update ∧
        s'.events.toList.take s.events.size = s.events.toList ∧
        s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput
    | .error _ _ => False

end IsaWitness.Std.Translate
