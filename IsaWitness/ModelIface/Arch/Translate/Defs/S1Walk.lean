module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Defs.Walk

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.S1Walk` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.S1Walk`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Loop.WalkLoopBodies

omit hMF in
/-- What `AArch64_S1Walk` needs beyond the loop (`WalkEnv`), in a state with `s0`'s registers: the
parameter-bridge
obligations of its prologue and of the leaf checks after the loop. -/
structure S1Env {c : Cfg} {wp : S1TTWParams} {regime : Regime} {s0 : State} (env : WalkEnv c wp
    regime s0)
    (accdesc : AccessDescriptor) (va : BitVec 64) (PR : Permissions → TablePerms → Prop) where
  tlbOff : RegsVal (readReg Register.__tlb_enabled) s0 false
  epd : RegsRuns (AArch64_S1EPD regime va) s0 (· = BitVec.ofBool c.epd)
  /-- The initial walk state: only the fields the walk uses (the rest are oracle draws). -/
  initOk : RegsRuns (AArch64_S1InitialTTWState wp va regime accdesc.ss) s0 (fun w =>
    w.level = (c.startLevel : Int) ∧ w.baseaddress.address.toNat = c.tableBase0 ∧
    w.baseaddress.paspace = PASpace.PAS_NonSecure ∧ w.disch = 0#1 ∧ PR w.permissions {})
  mecid : RegsFrameOk (AArch64_TTWalkMECID wp.emec regime accdesc.ss) s0
  dcache : RegsRuns (AArch64_S1DCacheEnabled regime) s0 (fun _ => True)
  nc : RegsFrameOk (NormalNCMemAttr ()) s0
  slOk : ∀ w : TTWState, w.level = (c.startLevel : Int) → w.baseaddress.address.toNat = c.tableBase0
      →
    RegsRuns (AArch64_S1SLTTEntryAddress w.level wp va w.baseaddress) s0
      (fun a => a.address.toNat = c.descAddr c.startLevel c.tableBase0 va)
  stageOA : ∀ L d ns, LeafState env L d ns → RegsRuns (StageOA va 0#1 wp.tgx ns) s0
    (fun oa => oa.address.toNat = c.outputAddr L (c.leafBase L d.toNat) d.toNat va)
  cbVal : ∀ (d : BitVec 64) (L : Nat), (env.cbF d (L : Int) == 1#1) = c.contiguous L d.toNat
  cbFault : ∀ L : Nat, (L = 3 ∨ c.blockOK L = true) → (∃ d, c.contiguous L d = true) → RegsRuns
      (AArch64_ContiguousBitFaults 0#1 wp.txsz wp.tgx (L : Int)) s0
    (· = (decide (granuleBits c.tgx + stride c.tgx * (3 - L) + contiguousLog c.tgx L > c.iaBits) &&
            c.contigFault))
  nT : ∀ d : BitVec 64, RegsRuns (AArch64_BlocknTFaults 0#1 d) s0 (· = (d.getLsbD 16 && c.nTFault))
  /-- At a non-secure leaf (the walk's only output space here) the AMEC check never faults, whatever
    FEAT_MEC says. -/
  amec : ∀ d : BitVec 64, RegsVal (AArch64_S1AMECFault wp PASpace.PAS_NonSecure regime d) s0 false
  ha : (wp.ha == 0#1) = !c.ha

omit hMF in
/-- The result of the stage-1 walk, as the spec's `walkFrom` gives it. -/
def WalkOut {c : Cfg} {wp : S1TTWParams} {regime : Regime} {s0 : State} (env : WalkEnv c wp regime
    s0)
    (PR : Permissions → TablePerms → Prop) (f : FaultRecord)
    (w : Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms))
    (r : FaultRecord × AddressDescriptor × TTWState × BitVec 64) : Prop :=
  match w with
  | .error (k, l) => r.1 = { f with statuscode := faultCode k, level := (l : Int) }
  | .ok (lvl, a, d, tp) =>
      r.1 = { f with level := (lvl : Int) } ∧ r.2.1.paddress.address.toNat = a ∧
      r.2.2.2 = d ∧ LeafState env lvl d r.2.2.1 ∧ ∃ p, PR p tp ∧ env.OP p d r.2.2.1.permissions

end IsaWitness.Std.Translate.Proof
