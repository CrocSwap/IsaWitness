module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000


/-! # DISPRES-90 W6 / D331: `DBGDTR_EL0` write at EL0 under the TDCC scope atom

With `MDSCR_EL1.TDCC = 1` every EL0 debug-comms access traps (to EL1, or to EL2 under TGE), so the
write handler `DBGDTR_EL0_SysRegWrite_a660c156` never reaches `DBGDTR_EL0_write` (whose `DBGDTRRX_EL0` write is
outside the census data locations). `TdccOnAt` is the premise in the shape of `SpmOffAt`: it holds at every strong
state. The land derives it from the D331 call-state atom, since `MDSCR_EL1` is outside every footprint. -/

@[expose] public section

/-- EL0 debug-comms accesses trap: `MDSCR_EL1.TDCC = 1` at every strong state. -/
def TdccOnAt (W : Footprint) (sX : State) : Prop :=
  ∀ u : State, ExecInvW W sX u → _get_MDSCR_EL1_Type_TDCC (Register.MDSCR_EL1.get u.regs) = 1#1

end

public section

/-- Query bind for `MDSCR_EL1` under `TdccOnAt`: the continuation gets `TDCC = 1`. -/
theorem g_readMDSCR_tdcc_bind {W : Footprint} {sX : State} {Is' Iw E : State → Prop} {β : Type}
    {k : BitVec 64 → SailM β} (hD : TdccOnAt W sX)
    (hk : ∀ v, _get_MDSCR_EL1_Type_TDCC v = 1#1 → G (ExecInvW W sX) Is' Iw E (k v)) :
    G (ExecInvW W sX) Is' Iw E ((readReg Register.MDSCR_EL1 : SailM (BitVec 64)) >>= k) := fun s hs =>
  hk _ (hD s hs) s hs

/-- **`RootOK` for `DBGDTR_EL0_SysRegWrite_a660c15660434176`** under `TdccOnAt`, split on `el2At`. -/
theorem rootOK_tdcc_DBGDTR_EL0_SysRegWrite_a660c15660434176_part (b : Bool) (W : Footprint) (sX : State)
    (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W)
    (hT : EL3SysTrapsAt W sX) (hD : TdccOnAt W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) (hE : SimdAccess.el2At sX.regs = b) :
    GT W sX (_root_.ArmFull.Functions.DBGDTR_EL0_SysRegWrite_a660c15660434176 el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.DBGDTR_EL0_SysRegWrite_a660c15660434176
  simp only [bind_assoc, pure_bind]
  cases b
  all_goals (repeat' (first
    | (refine g_readMDSCR_tdcc_bind hD (fun _ hTd => ?_); simp only [hTd, beq_self_eq_true, ↓reduceIte])
    | sys_step))

/-- **`RootOK W sX DBGDTR_EL0_SysRegWrite_a660c156`** from the dispatch context and the TDCC premise (D331). -/
theorem rootOK_tdcc_DBGDTR_EL0_SysRegWrite_a660c15660434176 {W : Footprint} {sX : State} (ctx : SysRegCtx W sX)
    (hD : TdccOnAt W sX) : RootOK W sX _root_.ArmFull.Functions.DBGDTR_EL0_SysRegWrite_a660c15660434176 :=
  fun el op0 op1 CRn op2 CRm t ht =>
    rootOK_tdcc_DBGDTR_EL0_SysRegWrite_a660c15660434176_part (SimdAccess.el2At sX.regs) W sX ctx.fp ctx.a64 ctx.wd
      ctx.t3 hD el op0 op1 CRn op2 CRm t ht rfl

end

end IsaWitness.Std.Cycle.Proof.SysGen
