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
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0005

/-! Half of the okS proof for `AMEVCNTR0_EL0_SysRegRead_a4167a2ccc34a8ca` (boss 22:02Z split, as D215): the case `el2At sX.regs = false`.
Assembled in `L_pl1_c0005b`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

public theorem okS_part_false_AMEVCNTR0_EL0_SysRegRead_a4167a2ccc34a8ca (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W)
    (hW : ∀ l ∈ [Loc.gpr ⟨0, by decide⟩, Loc.gpr ⟨1, by decide⟩, Loc.gpr ⟨2, by decide⟩, Loc.gpr ⟨3, by decide⟩, Loc.gpr ⟨4, by decide⟩, Loc.gpr ⟨5, by decide⟩, Loc.gpr ⟨6, by decide⟩, Loc.gpr ⟨7, by decide⟩, Loc.gpr ⟨8, by decide⟩, Loc.gpr ⟨9, by decide⟩, Loc.gpr ⟨10, by decide⟩, Loc.gpr ⟨11, by decide⟩, Loc.gpr ⟨12, by decide⟩, Loc.gpr ⟨13, by decide⟩, Loc.gpr ⟨14, by decide⟩, Loc.gpr ⟨15, by decide⟩, Loc.gpr ⟨16, by decide⟩, Loc.gpr ⟨17, by decide⟩, Loc.gpr ⟨18, by decide⟩, Loc.gpr ⟨19, by decide⟩, Loc.gpr ⟨20, by decide⟩, Loc.gpr ⟨21, by decide⟩, Loc.gpr ⟨22, by decide⟩, Loc.gpr ⟨23, by decide⟩, Loc.gpr ⟨24, by decide⟩, Loc.gpr ⟨25, by decide⟩, Loc.gpr ⟨26, by decide⟩, Loc.gpr ⟨27, by decide⟩, Loc.gpr ⟨28, by decide⟩, Loc.gpr ⟨29, by decide⟩, Loc.gpr ⟨30, by decide⟩], l ∈ W)
    (hT : EL3SysTrapsAt W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) (hE : SimdAccess.el2At sX.regs = false) :
    G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_a4167a2ccc34a8ca el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_a4167a2ccc34a8ca
  repeat' sys_step
  all_goals sys_mem

end IsaWitness.Std.Cycle.Proof.SysGen
