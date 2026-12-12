module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenT
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGpr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPsX
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! `MSR POR_EL0, Xt` at EL0 (decision 209 / D172): with `SCR_EL3.PIEn = 0` at the decode-start state `sX` (RES0 on
GB10, `S3HypBase.el3SysTrapRes0`, carried to `sX` by the dispatch proof), every path traps (Undefined, EL1/EL2/EL3
system-access trap) before the `POR_EL0` write. `SCR_EL3` is an entry-read location, so `ExecInvW` fixes it to the
value at `sX`. -/

public section

theorem scr_eq_of_execInvW {W : Footprint} {sX s : State} (h : ExecInvW W sX s) :
    Register.SCR_EL3.get s.regs = Register.SCR_EL3.get sX.regs := by
  have hA := h.1.2 (.bBitVec_64 .SCR_EL3) (by decide)
  rw [← hA]; rfl

theorem g_readSCR_const {Pre Is Iw E : State → Prop} {β : Type} {c : BitVec 64} {k : BitVec 64 → SailM β}
    (hc : ∀ s, Pre s → Register.SCR_EL3.get s.regs = c) (h : G Pre Is Iw E (k c)) :
    G Pre Is Iw E (readReg Register.SCR_EL3 >>= k) := fun s hs => by
  have r : (readReg Register.SCR_EL3 : SailM (BitVec 64)) s = .ok c s := by rw [← hc s hs]; rfl
  have e : (readReg Register.SCR_EL3 >>= k : SailM β) s = k c s := by simp only [bind, EStateM.bind, r]
  rw [e]; exact h s hs

theorem okT_POR_EL0_pien (W : Footprint) (sX : State)
    (hP : _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get sX.regs) = 0#1)
    (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W)
    (hT : EL3SysTrapsAt W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (_ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (POR_EL0_SysRegWrite_ebaa371431c9b104 el op0 op1 CRn op2 CRm t) := by
  unfold POR_EL0_SysRegWrite_ebaa371431c9b104
  repeat' (first
    | (sys_bind_head readReg;
        refine g_readSCR_const (c := Register.SCR_EL3.get sX.regs) (fun _ h => scr_eq_of_execInvW h) ?_;
        simp only [hP, beq_self_eq_true, Bool.and_true])
    | sys_step)

end

end IsaWitness.Std.Cycle.Proof.SysGen
