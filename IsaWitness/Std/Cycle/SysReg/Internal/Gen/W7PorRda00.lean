module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
import IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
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
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPsX
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3

/-! Part of the okT proof for `POR_EL0_SysRegRead_b50bc065c1491be2` (D339 split): `el2At sX.regs = true`, `HCR_EL2.E2H = 0`,
`HCR_EL2.TGE = 0` at `sX`. The `HCR_EL2` reads are fixed to `sX` (entry-read location), so every E2H/TGE test decides.
Assembled in `W7PorRda`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- `HCR_EL2` is an entry-read location, so `ExecInvW` fixes its value to the one at `sX`. -/
private theorem g_readHCR_const {W : Footprint} {sX : State} {Is Iw E : State → Prop} {β : Type}
    {k : BitVec 64 → SailM β} (h : G (ExecInvW W sX) Is Iw E (k (Register.HCR_EL2.get sX.regs))) :
    G (ExecInvW W sX) Is Iw E (readReg Register.HCR_EL2 >>= k) := fun s hs => by
  have hc : Register.HCR_EL2.get s.regs = Register.HCR_EL2.get sX.regs := by
    have hA := hs.1.2 (.bBitVec_64 .HCR_EL2) (by decide)
    rw [← hA]; rfl
  have r : (readReg Register.HCR_EL2 : SailM (BitVec 64)) s = .ok (Register.HCR_EL2.get sX.regs) s := by
    rw [← hc]; rfl
  have e : (readReg Register.HCR_EL2 >>= k : SailM β) s = k (Register.HCR_EL2.get sX.regs) s := by
    simp only [bind, EStateM.bind, r]
  rw [e]; exact h s hs

public theorem okT_part_true_00_POR_EL0_SysRegRead_b50bc065c1491be2 (W : Footprint) (sX : State) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) (hE : SimdAccess.el2At sX.regs = true)
    (hH : _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get sX.regs) = 0#1)
    (hG : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get sX.regs) = 0#1) :
    G (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (_root_.ArmFull.Functions.POR_EL0_SysRegRead_b50bc065c1491be2 el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.POR_EL0_SysRegRead_b50bc065c1491be2
  have hx : ∀ v : BitVec 64, Pt W sX (X_set t 64 v) := by
    have hn : t.toNat < 2^5 := by omega
    have he : t = ((BitVec.ofNat 5 t.toNat).toNat : Int) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
    rw [he]
    exact pt_x_set64 W sX _
  repeat' (first
    | (sys_phead X_set; exact g_of_pt (hx _))
    | (sys_phead __UNKNOWN_bits; exact g_of_ps (ps_unknownBits _))
    | (sys_bind_head readReg; refine g_readHCR_const ?_; simp only [hH, hG])
    | sys_step)
  all_goals exact fun _ h => nomatch h

end IsaWitness.Std.Cycle.Proof.SysGen
