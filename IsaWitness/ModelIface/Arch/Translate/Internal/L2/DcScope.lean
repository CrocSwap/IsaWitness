module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.ModelIface.Arch.Translate.Internal.L2.S1Top
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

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
