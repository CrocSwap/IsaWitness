module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbeT
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbeT
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section
variable {Pre Is Iw E : State → Prop}

open IsaWitness.Std.Regime

/-! ## Seed lemmas: config queries with a closed form (`Kit/Regime`) whose state changes only the choice counters -/

theorem g_run_same {α : Type} {m : SailM α} {v : State → α} {t : State → State}
    (hrun : ∀ s, Pre s → m s = .ok (v s) (t s)) (hr : ∀ s, (t s).regs = s.regs) (hm : ∀ s, (t s).mem = s.mem)
    (ht : ∀ s, (t s).tags = s.tags) (hI : ∀ s u, u.regs = s.regs → u.mem = s.mem → u.tags = s.tags → Pre s → Is u) :
    G Pre Is Iw E m := by
  unfold G; intro s hs
  show RunOK2 Is Iw E (m s)
  rw [hrun s hs]; exact hI s (t s) (hr s) (hm s) (ht s) hs

theorem sI_same {W : Footprint} {sX : State} : ∀ s u : State, u.regs = s.regs → u.mem = s.mem → u.tags = s.tags →
    ExecInvW W sX s → ExecInvW W sX u := fun _ _ hr hm ht h => execInvW_same hr hm ht h
theorem wI_same {sX : State} : ∀ s u : State, u.regs = s.regs → u.mem = s.mem → u.tags = s.tags →
    ExecW sX s → ExecW sX u := fun _ _ hr hm ht h => execW_same hr hm ht h

theorem noA32_of_execW {sX s : State} (h : ExecW sX s) : noAArch32Above s.regs := (userCtx_of_execW h).noAArch32Above

theorem bump_memG (n : Nat) (s : State) : (bumpState n s).mem = s.mem := rfl

theorem elK_memG (el : BitVec 2) (sec : Bool) (s : State) : (elK el sec s).2.mem = s.mem := by
  unfold elK; dsimp only; repeat' split <;> try rfl

theorem isSecureBelowEL3_memG (s : State) : (isSecureBelowEL3 s).2.mem = s.mem := by
  unfold isSecureBelowEL3; repeat' split <;> try rfl

theorem elUsing_memG (el : BitVec 2) (s : State) : (elUsing el s).2.mem = s.mem := by
  simp only [elUsing, elK_memG, bump_memG, isSecureBelowEL3_memG]

theorem isSecureEL2Enabled_memG (s : State) : (isSecureEL2Enabled s).2.mem = s.mem := by
  unfold isSecureEL2Enabled; repeat' split <;> simp [elUsing_memG]

theorem el2Enabled_memG (s : State) : (el2Enabled s).2.mem = s.mem := by
  unfold el2Enabled
  all_goals try (by_cases h2 : haveEL s.regs EL2 <;> by_cases h3 : haveEL s.regs EL3 <;> by_cases hn : _get_SCRType_NS (scrGen s.regs) = 1#1 <;> simp [h2, h3, hn, isSecureEL2Enabled_memG, bump_memG])

theorem elIsInHost0_memG (s : State) : (elIsInHost0 s).2.mem = s.mem := by
  unfold elIsInHost0; dsimp only
  all_goals try (by_cases hv : featureAt s.regs .FEAT_VHE <;> by_cases hu : (elUsing EL2 s).1 <;> by_cases he : (el2Enabled (elUsing EL2 s).2).1 <;> simp [hv, hu, he, elUsing_memG, el2Enabled_memG])

theorem s1Regime0_memG (s : State) : (s1Regime0 s).2.mem = s.mem := by
  unfold s1Regime0; dsimp only
  all_goals try (by_cases h3 : haveEL s.regs EL3 <;> by_cases hu : (elUsing EL3 s).1 <;> by_cases hn : (_get_SCR_Type_NS (Register.SCR.get s.regs) == 0#1) = true <;> by_cases hv : featureAt s.regs .FEAT_VHE <;> simp_all [elUsing_regs, elUsing_memG, elIsInHost0_memG])

theorem tbiPre_memG (s : State) : (tbiPre s).2.mem = s.mem := by
  simp [tbiPre, s1Regime0_memG, bump_memG]

theorem effTbi0_memG (addr : BitVec 64) (i : Bool) (s : State) : (effTbi0 addr i s).2.mem = s.mem := by
  unfold effTbi0 tbiPair; dsimp only
  repeat' split
  all_goals simp [elUsing_memG, tbiPre_memG, elIsInHost0_memG]

theorem addrTop0_memG (addr : BitVec 64) (i : Bool) (s : State) : (addrTop0 addr i s).2.mem = s.mem := by
  unfold addrTop0; dsimp only
  all_goals try (split <;> simp [elUsing_memG, s1Regime0_memG, effTbi0_memG])

theorem branchAddr0_memG (v : BitVec 64) (s : State) : (branchAddr0 v s).2.mem = s.mem := by
  unfold branchAddr0; dsimp only
  all_goals try (split <;> simp [addrTop0_memG])

theorem bump_tagsG (n : Nat) (s : State) : (bumpState n s).tags = s.tags := rfl

theorem elK_tagsG (el : BitVec 2) (sec : Bool) (s : State) : (elK el sec s).2.tags = s.tags := by
  unfold elK; dsimp only; repeat' split <;> try rfl

theorem isSecureBelowEL3_tagsG (s : State) : (isSecureBelowEL3 s).2.tags = s.tags := by
  unfold isSecureBelowEL3; repeat' split <;> try rfl

theorem elUsing_tagsG (el : BitVec 2) (s : State) : (elUsing el s).2.tags = s.tags := by
  simp only [elUsing, elK_tagsG, bump_tagsG, isSecureBelowEL3_tagsG]

theorem isSecureEL2Enabled_tagsG (s : State) : (isSecureEL2Enabled s).2.tags = s.tags := by
  unfold isSecureEL2Enabled; repeat' split <;> simp

theorem el2Enabled_tagsG (s : State) : (el2Enabled s).2.tags = s.tags := by
  unfold el2Enabled
  all_goals try (by_cases h2 : haveEL s.regs EL2 <;> by_cases h3 : haveEL s.regs EL3 <;> by_cases hn : _get_SCRType_NS (scrGen s.regs) = 1#1 <;> simp [h2, h3, hn, isSecureEL2Enabled_tagsG, bump_tagsG])

theorem elIsInHost0_tagsG (s : State) : (elIsInHost0 s).2.tags = s.tags := by
  unfold elIsInHost0; dsimp only
  all_goals try (by_cases hv : featureAt s.regs .FEAT_VHE <;> by_cases hu : (elUsing EL2 s).1 <;> by_cases he : (el2Enabled (elUsing EL2 s).2).1 <;> simp [hv, hu, he, elUsing_regs, elUsing_tagsG, el2Enabled_regs, el2Enabled_tagsG])

theorem s1Regime0_tagsG (s : State) : (s1Regime0 s).2.tags = s.tags := by
  unfold s1Regime0; dsimp only
  all_goals try (by_cases h3 : haveEL s.regs EL3 <;> by_cases hu : (elUsing EL3 s).1 <;> by_cases hn : (_get_SCR_Type_NS (Register.SCR.get s.regs) == 0#1) = true <;> by_cases hv : featureAt s.regs .FEAT_VHE <;> simp_all [elUsing_regs, elUsing_tagsG, elIsInHost0_regs, elIsInHost0_tagsG])

theorem tbiPre_tagsG (s : State) : (tbiPre s).2.tags = s.tags := by
  simp [tbiPre, s1Regime0_tagsG, bump_tagsG]

theorem effTbi0_tagsG (addr : BitVec 64) (i : Bool) (s : State) : (effTbi0 addr i s).2.tags = s.tags := by
  unfold effTbi0 tbiPair; dsimp only
  repeat' split
  all_goals simp [elUsing_regs, elUsing_tagsG, tbiPre_regs, tbiPre_tagsG, elIsInHost0_regs, elIsInHost0_tagsG]

theorem addrTop0_tagsG (addr : BitVec 64) (i : Bool) (s : State) : (addrTop0 addr i s).2.tags = s.tags := by
  unfold addrTop0; dsimp only
  all_goals try (split <;> simp [elUsing_regs, elUsing_tagsG, s1Regime0_regs, s1Regime0_tagsG, effTbi0_regs, effTbi0_tagsG])

theorem branchAddr0_tagsG (v : BitVec 64) (s : State) : (branchAddr0 v s).2.tags = s.tags := by
  unfold branchAddr0; dsimp only
  all_goals try (split <;> simp [addrTop0_regs, addrTop0_tagsG])

theorem okS.ArmFull.Functions.ELUsingAArch32 {W : Footprint} {sX : State} {Iw E : State → Prop} (el : BitVec 2) (h : el ≠ EL0) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ArmFull.Functions.ELUsingAArch32 el) :=
  g_run_same (fun s _ => elUsing_run el s h) (fun s => elUsing_regs el s) (fun s => elUsing_memG el s) (fun s => elUsing_tagsG el s) sI_same
theorem okW.ArmFull.Functions.ELUsingAArch32 {_ : Footprint} {sX : State} {Iw E : State → Prop} (el : BitVec 2) (h : el ≠ EL0) :
    G (ExecW sX) (ExecW sX) Iw E (ArmFull.Functions.ELUsingAArch32 el) :=
  g_run_same (fun s _ => elUsing_run el s h) (fun s => elUsing_regs el s) (fun s => elUsing_memG el s) (fun s => elUsing_tagsG el s) wI_same

theorem okS.ArmFull.Functions.ELStateUsingAArch32 {W : Footprint} {sX : State} {Iw E : State → Prop} (el : BitVec 2) (sec : Bool) (h : el ≠ EL0) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ArmFull.Functions.ELStateUsingAArch32 el sec) :=
  g_run_same (fun s _ => elState_run el sec s h) (fun _ => (elK_regs el sec _).trans rfl) (fun _ => (elK_memG el sec _).trans rfl) (fun _ => (elK_tagsG el sec _).trans rfl) sI_same

theorem okW.ArmFull.Functions.ELStateUsingAArch32 {_ : Footprint} {sX : State} {Iw E : State → Prop} (el : BitVec 2) (sec : Bool) (h : el ≠ EL0) :
    G (ExecW sX) (ExecW sX) Iw E (ArmFull.Functions.ELStateUsingAArch32 el sec) :=
  g_run_same (fun s _ => elState_run el sec s h) (fun _ => (elK_regs el sec _).trans rfl) (fun _ => (elK_memG el sec _).trans rfl) (fun _ => (elK_tagsG el sec _).trans rfl) wI_same

theorem okS.ArmFull.Functions.EL2Enabled {W : Footprint} {sX : State} {Iw E : State → Prop}  :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ArmFull.Functions.EL2Enabled ()) :=
  g_run_same (fun s _ => el2Enabled_run s) (fun s => el2Enabled_regs s) (fun s => el2Enabled_memG s) (fun s => el2Enabled_tagsG s) sI_same

theorem okW.ArmFull.Functions.EL2Enabled {_ : Footprint} {sX : State} {Iw E : State → Prop}  :
    G (ExecW sX) (ExecW sX) Iw E (ArmFull.Functions.EL2Enabled ()) :=
  g_run_same (fun s _ => el2Enabled_run s) (fun s => el2Enabled_regs s) (fun s => el2Enabled_memG s) (fun s => el2Enabled_tagsG s) wI_same

theorem okS.ArmFull.Functions.IsSecureEL2Enabled {W : Footprint} {sX : State} {Iw E : State → Prop}  :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ArmFull.Functions.IsSecureEL2Enabled ()) :=
  g_run_same (fun s _ => isSecureEL2Enabled_run s) (fun s => isSecureEL2Enabled_regs s) (fun s => isSecureEL2Enabled_memG s) (fun s => isSecureEL2Enabled_tagsG s) sI_same

theorem okW.ArmFull.Functions.IsSecureEL2Enabled {_ : Footprint} {sX : State} {Iw E : State → Prop}  :
    G (ExecW sX) (ExecW sX) Iw E (ArmFull.Functions.IsSecureEL2Enabled ()) :=
  g_run_same (fun s _ => isSecureEL2Enabled_run s) (fun s => isSecureEL2Enabled_regs s) (fun s => isSecureEL2Enabled_memG s) (fun s => isSecureEL2Enabled_tagsG s) wI_same

theorem okS.ArmFull.Functions.ELIsInHost {W : Footprint} {sX : State} {Iw E : State → Prop} (el : BitVec 2) (h : el = EL0) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ArmFull.Functions.ELIsInHost el) :=
  by subst h; exact g_run_same (fun s hs => elIsInHost0_run s) (fun s => elIsInHost0_regs s) (fun s => elIsInHost0_memG s) (fun s => elIsInHost0_tagsG s) sI_same

theorem okW.ArmFull.Functions.ELIsInHost {_ : Footprint} {sX : State} {Iw E : State → Prop} (el : BitVec 2) (h : el = EL0) :
    G (ExecW sX) (ExecW sX) Iw E (ArmFull.Functions.ELIsInHost el) :=
  by subst h; exact g_run_same (fun s hs => elIsInHost0_run s) (fun s => elIsInHost0_regs s) (fun s => elIsInHost0_memG s) (fun s => elIsInHost0_tagsG s) wI_same

theorem okS.ArmFull.Functions.S1TranslationRegime {W : Footprint} {sX : State} {Iw E : State → Prop} (el : BitVec 2) (h : el = EL0) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ArmFull.Functions.S1TranslationRegime el) :=
  by subst h; exact g_run_same (fun s hs => s1Regime0_run s) (fun s => s1Regime0_regs s) (fun s => s1Regime0_memG s) (fun s => s1Regime0_tagsG s) sI_same

theorem okW.ArmFull.Functions.S1TranslationRegime {_ : Footprint} {sX : State} {Iw E : State → Prop} (el : BitVec 2) (h : el = EL0) :
    G (ExecW sX) (ExecW sX) Iw E (ArmFull.Functions.S1TranslationRegime el) :=
  by subst h; exact g_run_same (fun s hs => s1Regime0_run s) (fun s => s1Regime0_regs s) (fun s => s1Regime0_memG s) (fun s => s1Regime0_tagsG s) wI_same

theorem okS.ArmFull.Functions.EffectiveTBI {W : Footprint} {sX : State} {Iw E : State → Prop} (a : BitVec 64) (i : Bool) (el : BitVec 2) (h : el = EL0) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ArmFull.Functions.EffectiveTBI a i el) :=
  by subst h; exact g_run_same (fun s hs => effTbi0_run a i s (effTbiOk_of s (noA32_of_execW (hs.1.1)))) (fun s => effTbi0_regs a i s) (fun s => effTbi0_memG a i s) (fun s => effTbi0_tagsG a i s) sI_same

theorem okW.ArmFull.Functions.EffectiveTBI {_ : Footprint} {sX : State} {Iw E : State → Prop} (a : BitVec 64) (i : Bool) (el : BitVec 2) (h : el = EL0) :
    G (ExecW sX) (ExecW sX) Iw E (ArmFull.Functions.EffectiveTBI a i el) :=
  by subst h; exact g_run_same (fun s hs => effTbi0_run a i s (effTbiOk_of s (noA32_of_execW (id hs)))) (fun s => effTbi0_regs a i s) (fun s => effTbi0_memG a i s) (fun s => effTbi0_tagsG a i s) wI_same

theorem okS.ArmFull.Functions.AddrTop {W : Footprint} {sX : State} {Iw E : State → Prop} (a : BitVec 64) (i : Bool) (el : BitVec 2) (h : el = EL0) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ArmFull.Functions.AddrTop a i el) :=
  by subst h; exact g_run_same (fun s hs => addrTop0_run a i s (addrTopOk_of s (noA32_of_execW (hs.1.1)))) (fun s => addrTop0_regs a i s) (fun s => addrTop0_memG a i s) (fun s => addrTop0_tagsG a i s) sI_same

theorem okW.ArmFull.Functions.AddrTop {_ : Footprint} {sX : State} {Iw E : State → Prop} (a : BitVec 64) (i : Bool) (el : BitVec 2) (h : el = EL0) :
    G (ExecW sX) (ExecW sX) Iw E (ArmFull.Functions.AddrTop a i el) :=
  by subst h; exact g_run_same (fun s hs => addrTop0_run a i s (addrTopOk_of s (noA32_of_execW (id hs)))) (fun s => addrTop0_regs a i s) (fun s => addrTop0_memG a i s) (fun s => addrTop0_tagsG a i s) wI_same

theorem okS.ArmFull.Functions.AArch64_BranchAddr {W : Footprint} {sX : State} {Iw E : State → Prop} (v : BitVec 64) (el : BitVec 2) (h : el = EL0) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ArmFull.Functions.AArch64_BranchAddr v el) :=
  by subst h; exact g_run_same (fun s hs => branchAddr0_run v s (userCtx_of_execW (hs.1.1)).aarch64 (userCtx_of_execW (hs.1.1)).aa64el0 (addrTopOk_of s (noA32_of_execW (hs.1.1)))) (fun s => branchAddr0_regs v s) (fun s => branchAddr0_memG v s) (fun s => branchAddr0_tagsG v s) sI_same

theorem okW.ArmFull.Functions.AArch64_BranchAddr {_ : Footprint} {sX : State} {Iw E : State → Prop} (v : BitVec 64) (el : BitVec 2) (h : el = EL0) :
    G (ExecW sX) (ExecW sX) Iw E (ArmFull.Functions.AArch64_BranchAddr v el) :=
  by subst h; exact g_run_same (fun s hs => branchAddr0_run v s (userCtx_of_execW (id hs)).aarch64 (userCtx_of_execW (id hs)).aa64el0 (addrTopOk_of s (noA32_of_execW (id hs)))) (fun s => branchAddr0_regs v s) (fun s => branchAddr0_memG v s) (fun s => branchAddr0_tagsG v s) wI_same


theorem usingAArch32_run' (s : State) (a64 : haveAArch64 s.regs = true) (nrw : s.regs.PSTATE.nRW = 0#1) :
    UsingAArch32 () s = .ok false s := by
  cases feature : featureAt s.regs .FEAT_AA32EL0 <;>
    simp [UsingAArch32, HaveAArch32, haveAArch64_run,
      bind, EStateM.bind, PreSail.readReg_apply, nrw, a64, feature, ArmFull.assert, PreSail.assert, pure, EStateM.pure]

theorem okS.ArmFull.Functions.UsingAArch32 {W : Footprint} {sX : State} {Iw E : State → Prop} :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ArmFull.Functions.UsingAArch32 ()) :=
  g_run_same (t := id) (v := fun _ => false)
    (fun s hs => usingAArch32_run' s (haveAArch64_of_execW hs.1.1) (userCtx_of_execW hs.1.1).aarch64)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) sI_same
theorem okW.ArmFull.Functions.UsingAArch32 {sX : State} {Iw E : State → Prop} :
    G (ExecW sX) (ExecW sX) Iw E (ArmFull.Functions.UsingAArch32 ()) :=
  g_run_same (t := id) (v := fun _ => false)
    (fun s hs => usingAArch32_run' s (haveAArch64_of_execW hs) (userCtx_of_execW hs).aarch64)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) wI_same

end

public section
-- #sys_gen_roots ArmFull.Functions.AArch64_CheckSystemAccess
end

end IsaWitness.Std.Cycle.Proof.SysGen
