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
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0716
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0716bx
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0716by

/-! okS for `AMEVCNTR0_EL0_SysRegRead_f7357452cbdf2767` with the generator's `#sys_gen_roots` statement, split on `el2At sX.regs`
(`L_pl1_c0716bx` / `L_pl1_c0716by`) to keep each module under the 60 s budget (about 80 s as one module). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

public theorem okS.ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_f7357452cbdf2767 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W)
    (hW : ∀ l ∈ [Loc.gpr ⟨0, by decide⟩, Loc.gpr ⟨1, by decide⟩, Loc.gpr ⟨2, by decide⟩, Loc.gpr ⟨3, by decide⟩, Loc.gpr ⟨4, by decide⟩, Loc.gpr ⟨5, by decide⟩, Loc.gpr ⟨6, by decide⟩, Loc.gpr ⟨7, by decide⟩, Loc.gpr ⟨8, by decide⟩, Loc.gpr ⟨9, by decide⟩, Loc.gpr ⟨10, by decide⟩, Loc.gpr ⟨11, by decide⟩, Loc.gpr ⟨12, by decide⟩, Loc.gpr ⟨13, by decide⟩, Loc.gpr ⟨14, by decide⟩, Loc.gpr ⟨15, by decide⟩, Loc.gpr ⟨16, by decide⟩, Loc.gpr ⟨17, by decide⟩, Loc.gpr ⟨18, by decide⟩, Loc.gpr ⟨19, by decide⟩, Loc.gpr ⟨20, by decide⟩, Loc.gpr ⟨21, by decide⟩, Loc.gpr ⟨22, by decide⟩, Loc.gpr ⟨23, by decide⟩, Loc.gpr ⟨24, by decide⟩, Loc.gpr ⟨25, by decide⟩, Loc.gpr ⟨26, by decide⟩, Loc.gpr ⟨27, by decide⟩, Loc.gpr ⟨28, by decide⟩, Loc.gpr ⟨29, by decide⟩, Loc.gpr ⟨30, by decide⟩], l ∈ W)
    (hT : EL3SysTrapsAt W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.AMEVCNTR0_EL0_SysRegRead_f7357452cbdf2767 el op0 op1 CRn op2 CRm t) := by
  cases hE : SimdAccess.el2At sX.regs
  · exact okS_part_false_AMEVCNTR0_EL0_SysRegRead_f7357452cbdf2767 W sX hFp ha64 _hd hW hT el op0 op1 CRn op2 CRm t ht hE
  · exact okS_part_true_AMEVCNTR0_EL0_SysRegRead_f7357452cbdf2767 W sX hFp ha64 _hd hW hT el op0 op1 CRn op2 CRm t ht hE

end IsaWitness.Std.Cycle.Proof.SysGen
