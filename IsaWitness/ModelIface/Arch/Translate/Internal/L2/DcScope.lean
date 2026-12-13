module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.S1Top
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

omit hMF in
/-- By-VA maintenance never transfers data. DC ZVA is a non-fetch write. -/
def DcKind (acc : AccessDescriptor) : Prop :=
  acc.read = false ∧
    ((acc.acctype = .AccessType_DC ∧ acc.write = false) ∨
     (acc.acctype = .AccessType_IC ∧ acc.write = false) ∨
     (acc.acctype = .AccessType_DCZero ∧ acc.write = true))

omit hMF in
/-- Cache-only scope for the aligned translation requested by the three cache constructors. -/
structure DcScope (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) : Prop where
  cfg : cfgAt s va = some c
  el0 : acc.el = EL0
  nonsecure : acc.ss = SecurityState.SS_NonSecure
  kind : DcKind acc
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

omit hMF in
/-- A real descriptor change must have the same update as an allowed translation.
For a successful DC ZVA, also retain the actual outcome of the aligned write. -/
def DcEvidence (c : Cfg) (m : PhysMem) (acc : AccessDescriptor) (va : BitVec 64)
    (o : Outcome) (up : Option LeafUpdate) : Prop :=
  (∀ lu, up = some lu → ∃ a alt, alt ∈ (translate c m a va).alts ∧ alt.update = some lu) ∧
  (acc.acctype = .AccessType_DCZero → ∀ pa ats ng gp, o = .ok pa ats ng gp →
    ∃ alt ∈ (translate c m (accessOf acc true) va).alts, alt.outcome = o) ∧
  (∀ k l, o = .fault k l → l ≤ 3)

omit hMF in
/-- Nonfetch translations preserve the entire register file, even at a guarded leaf. -/
def DcS1Post (s : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg) (f : FaultRecord)
    (t : State) (r : FaultRecord × AddressDescriptor) (u : State) : Prop :=
  ∃ o up evs, S1Out s va acc c f o r ∧ FrameUpd c.ee t u evs up ∧ DcEvidence c (memOf s) acc va o up

omit hMF in
def StDcS1 : Prop :=
  ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 : S1TTWParams},
    CfgFacts s va c wp0 → s.regs = s0.regs → ∀ {acc : AccessDescriptor}, DcScope s va acc c →
    ∀ (f : FaultRecord), f.statuscode = Fault.Fault_None → ∀ t : State, t.regs = s0.regs → t.mem =
        s.mem →
      Runs (AArch64_S1Translate f c.regime va true acc) t (DcS1Post s va acc c f t)

omit hMF in
/-- Preserve actual fault fields for maintenance and ordinary write permission semantics for ZVA. -/
def dcPermissionResult (c : Cfg) (acc : AccessDescriptor) (d : BitVec 64) (tp : TablePerms)
    (initial result : FaultRecord) : Prop :=
  result.level = initial.level ∧ result.access = initial.access ∧
    result.secondstage = initial.secondstage ∧ result.gpcf.gpf = initial.gpcf.gpf ∧
    (result = initial ∨ result.statuscode = .Fault_Permission) ∧
    (acc.acctype = .AccessType_DCZero → permissionResult c (accessOf acc true) d tp initial result)

omit hMF in
def dcAlignFault (c : Cfg) (acc : AccessDescriptor) (d : BitVec 64) : Bool :=
  (acc.acctype == .AccessType_DCZero) && (c.attrs (accessOf acc true) d.toNat).device

omit hMF in
def StDcAlignment : Prop :=
  ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {w : S1TTWParams} {acc : AccessDescriptor},
    DcScope s va acc c → ∀ (d : BitVec 64) (m : MemoryAttributes),
    (let a := c.attrs (accessOf acc true) d.toNat
     maRel a.mairByte (BitVec.ofNat 2 a.sh) m) →
    RegsVal (AArch64_S1HasAlignmentFault acc true w.ntlsmd m) s0 (dcAlignFault c acc d)

omit hMF in
def StDcPerms : Prop :=
  ∀ {s s0 : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (_hyp : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (_scope : DcScope s va acc c)
    (fault : FaultRecord) (ws : TTWState) (p : Permissions) (d : BitVec 64) (t : TablePerms),
    permRel p t →
    opRel c p d ws.permissions →
    (let attrs := c.attrs (accessOf acc true) d.toNat
     maRel attrs.mairByte (BitVec.ofNat 2 attrs.sh) ws.memattrs) →
    RegsRuns (AArch64_S1CheckPermissions fault c.regime ws w acc) s0
      (dcPermissionResult c acc d t fault)

omit hMF in
def StDcAlt : Prop :=
  ∀ (c : Cfg) (m : PhysMem) (acc : AccessDescriptor)
    (_hk : DcKind acc)
    (va : BitVec 64) (f : FaultRecord) (_hf : f.statuscode = Fault.Fault_None)
    (_hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false)
    (lvl a : Nat) (d : BitVec 64) (tp : TablePerms)
    (_hw : (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).2 = .ok (lvl, a, d, tp))
    (f2 : FaultRecord) (af db : Bool)
    (_hfault : let fa : FaultRecord := if dcAlignFault c acc d = true then
        { f with statuscode := Fault.Fault_Alignment, level := (lvl : Int) } else
            { f with level := (lvl : Int) }
      ((fa.statuscode == Fault.Fault_None) = true → dcPermissionResult c acc d tp fa f2) ∧
      ((fa.statuscode == Fault.Fault_None) = false → f2 = fa))
    (_hflags : descriptorFlagsRel c acc f2 d (af, db)),
    ∃ o, DcEvidence c m acc va o (leafUpdate a d af db) ∧
      match o with
      | .ok pa ats nG gp => f2.statuscode = Fault.Fault_None ∧
          pa = c.outputAddr lvl (c.leafBase lvl d.toNat) d.toNat va ∧ ats = c.attrs (accessOf acc
              true) d.toNat ∧
          nG = d.getLsbD 11 ∧ gp = d.getLsbD 50
      | .fault k l => f2.statuscode = k.code ∧ f2.level = (l : Int) ∧ f2.access = f.access

end IsaWitness.Std.Translate.Proof
