module
public import IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
public import IsaWitness.Std.Cycle.Proof.S3ReadyExec
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.UserView.Leak.Internal.Leak.ZeroLoopV3T
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {W : Footprint} {x s : State} (gap : GapCtx W x) (inv : ExecInvW W x s)
    (host : Translate.runVal (TranslationRegime EL0) x = some .Regime_EL20)
include gap inv host

theorem zero_controls :
    Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false ∧
    Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 ∧
    featureAt s.regs .FEAT_MTE2 = false ∧ featureAt s.regs .FEAT_TME = false := by
  obtain ⟨_, start, _, _, _, _, _, h, reach⟩ := gap.reach
  have ram := (reachExec_execInv h reach).2.1
  have mem : Mem.Store.MemPremises start := by cases h.tr <;> assumption
  have m := memPremises_of_execInvW ram inv (memPremises_reachExec h reach mem)
  obtain ⟨⟨tlb, rme⟩, reg, mde, hde⟩ := TypedMem.controls ram inv host
  exact ⟨tlb, rme, reg, mde, hde, m.noMTE2, TypedMem.noTme inv⟩

theorem zero_noDataV3 {regval va : BitVec 64} {acc : AccessDescriptor} {size : Int}
    (hk : acc.acctype = .AccessType_DCZero) (hel : acc.el = EL0)
    (off : ∀ (u m : State) (ad : AddressDescriptor), u.regs = s.regs → u.mem = s.mem →
      AArch64_TranslateAddress va acc true size u = .ok ad m →
      ∀ e ∈ eventDelta u m, ∀ pa n v k tag, e = .memRead pa n v k tag → pa >>> 16 ≠ GIC_BASE.toNat)
    {t : State} (hr : AArch64_DataMemZero regval va acc size s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveData s t := by
  obtain ⟨tlb, rme, reg, mde, hde, mte, tme⟩ := zero_controls gap inv host
  exact dataMemZero_V3T s tlb rme reg mde hde mte tme regval va acc size hk hel off s t rfl rfl hr

end
end IsaWitness.Std.Cycle.Proof
