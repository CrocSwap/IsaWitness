module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.NextState
public import IsaWitness.ModelIface.Arch.Translate.Internal.Entry
public import IsaWitness.ModelIface.Arch.Translate.Internal.Fetch

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

omit hMF in
/-- What the walk needs from the registers: the walk parameters are in scope and the register-only
queries the walk
makes return the values the configuration `c` records. Every field is an L4 obligation, discharged
once from
`cfgAt s va = some c` and `InScope`. -/
structure WalkEnv (c : Cfg) (wp : S1TTWParams) (regime : Regime) (s0 : State) where
  d128 : wp.d128 = 0#1
  ds : wp.ds = 0#1
  aie : wp.aie = 0#1
  pnch : wp.pnch = 0#1
  haft : wp.haft = 0#1
  pie : wp.pie = 0#1
  tgx : wp.tgx = c.tgx
  hpd : (wp.hpd == 0#1) = !c.hpd
  ee : (wp.ee == 1#1) = c.ee
  unp : HasUnprivileged regime = true
  accTTW : ∀ (tl : Bool) (vr : VARange) (acc : AccessDescriptor), RegsFrameOk (CreateAccDescS1TTW tl
      vr acc) s0
  rme : ∀ t : State, t.regs = s0.regs → HaveRME () t = .ok false t
  el2 : (regime == Regime.Regime_EL10) = true → RegsRuns (EL2Enabled ()) s0 (· = false)
  v56 : Bool
  v56Ok : RegsVal (Have56BitPAExt ()) s0 v56
  lpa : RegsVal (Have52BitPAExt ()) s0 c.lpa
  block : ∀ L : Nat, L ≤ 3 → RegsRuns (AArch64_BlockDescSupported 0#1 0#1 wp.tgx L) s0 (·
      = c.blockOK L)
  oor : ∀ a : BitVec 56, RegsRuns (AArch64_OAOutOfRange a 0#1 wp.ps wp.tgx) s0 (·
      = c.oaOutOfRange a.toNat)
  /-- What the table permissions after a table descriptor satisfy (oracle draws leave other fields
    unknown). -/
  TP : Permissions → BitVec 64 → Permissions → Prop
  tpOk : ∀ p d, RegsRuns (AArch64_S1ApplyTablePerms p d regime wp) s0 (TP p d)
  lbF : BitVec 64 → Nat → BitVec 56
  lbOk : ∀ (d : BitVec 64) (L : Nat), (L = 3 ∨ c.blockOK L = true) → RegsVal (AArch64_LeafBase d 0#1
      0#1 wp.tgx L) s0 (lbF d L)
  lbVal : ∀ (d : BitVec 64) (L : Nat), (L = 3 ∨ c.blockOK L = true) → (lbF d L).toNat = c.leafBase L
      d.toNat
  mairF : Int → BitVec 8
  mairOk : ∀ i, 0 ≤ i → i < 8 → RegsVal (AArch64_MAIRAttr i wp.mair2 wp.mair) s0 (mairF i)
  /-- What decoded attributes satisfy (the device field, for one, stays a draw for Normal memory).
    -/
  MA : BitVec 8 → BitVec 2 → MemoryAttributes → Prop
  decOk : ∀ i : Int, 0 ≤ i → i < 8 → ∀ sh, RegsRuns (S1DecodeMemAttrs (mairF i) sh true wp) s0 (MA
      (mairF i) sh)
  /-- What the leaf's output permissions satisfy. -/
  OP : Permissions → BitVec 64 → Permissions → Prop
  opOk : ∀ p d, RegsRuns (AArch64_S1ApplyOutputPerms p d regime wp) s0 (OP p d)
  cbF : BitVec 64 → Int → BitVec 1
  cbOk : ∀ (d : BitVec 64) (L : Int), RegsVal (AArch64_ContiguousBit wp.tgx 0#1 L d) s0 (cbF d L)

end IsaWitness.Std.Translate.Proof
