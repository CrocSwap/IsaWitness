module
public import IsaWitness.Std.Arch.Translate.Internal.L2.DcMapped
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Chip.GB10.DcMappedStart
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import IsaWitness.Chip.GB10.CycleEventsSat
import IsaWitness.Std.Cycle.Proof.S4Fetch

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
namespace IsaWitness.Chip.GB10.DcMappedSat
set_option autoImplicit false
set_option maxRecDepth 20000

private theorem fetch_result :
    okResult (translate wCfg (memOf (st false)) fetchAccess (st false).regs._PC) = some (0x20000, none) := by
  obtain ⟨ats, ng, gp, heq⟩ := fetch_ok
  obtain ⟨a', st', -, ha', -, hfa', -, -⟩ := ifetchAcc_run acc_eq
  rw [ha'] at hfa'
  rw [pc0, ← hfa']
  unfold okResult
  rw [heq]

private theorem fetch_view :
    fetchWord? (st false) (st false).regs._PC = some (CycleL2Sat.Mapped.wordAt false) := by
  have h := fetch_result
  rw [pc0] at h ⊢
  have hv := fetchWord_readWordLE (st false) 0#64 wCfg 0x20000 none cfg_eq (by decide) h
    (by intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide)
    (by
      change ∀ i < 4, ((st false).mem.get? (0x20000 + i)).isSome
      intro i hi
      rw [get?_st]
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel)
  rw [← read_add]
  exact hv

set_option maxHeartbeats 1200000 in
private theorem start_mapped (b : Bool) :
    Translate.Proof.DcMapped wCfg (memOf (st false)) ⟨false, false, b, true⟩ 0#64 0x20000 := by
  rw [memOf_st]
  refine ⟨?_, 3, 0x3000, 0x20743#64, {}, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · change (wCfg.attrs ⟨false, false, false, true⟩ (0x20743#64).toNat).device = false
    decide +kernel
  · rfl

/-- A real GB10 fetch reaches the pre-decode state with a normal writable mapping.
The footprint has the standard SEE entry and no additional form writes. -/
public theorem mapped_reach :
    ∃ (W : Footprint) (sX : State) (c : Translate.Cfg), GapCtx W sX ∧ ExecInvW W sX sX ∧
      cfgAt sX 0#64 = some c ∧ ∀ b : Bool,
      Translate.Proof.DcMapped c (memOf sX) ⟨false, false, b, true⟩ 0#64 0x20000 := by
  have H := startRW
  obtain ⟨req, s0, s1, hd, hp⟩ := no_pending
  obtain ⟨s2, drawn, s3, s4, hrc, hpre, hfa⟩ :=
    partPrefix_of_btt fullInventory (st false) wCfg wAcc H.toS3HypBase H.hnoReset req s0 s1 hd hp
  have hreach : ReachFetch (st false) s4 drawn := ⟨req, s0, s1, s2, s3, hd, hp, hrc, hpre, hfa⟩
  obtain ⟨-, hStep4, hPC, -, -, hMem4, hCfg4, hFW, hScopeT, -, -⟩ :=
    s4_chain fullInventory (st false) wCfg wAcc H.toS3HypBase H.hnoReset s4 drawn hreach
  have hal : (st false).regs._PC.toNat % 4 = 0 := by rw [pc0]; rfl
  have scope0 : FetchScope (st false) :=
    ⟨⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.noStep⟩, H.ready.cfg.debugOff.mdscr.1,
      ⟨wAcc, wCfg, H.hacc, inScopeRW⟩⟩
  have hw4 : fetchWord? s4 s4.regs._PC = some (CycleL2Sat.Mapped.wordAt false) := by
    rw [hFW, hPC]; exact fetch_view
  obtain ⟨sF, c4, pa, u, hF, hcfg, hok, hregs, hmem, _⟩ := s4_fetchInstr_mapped s4 (hScopeT scope0) _ hw4
  rw [hCfg4, hPC, pc0, cfg_eq] at hcfg
  cases hcfg
  have hm4 : memOf s4 = memOf (st false) := by unfold memOf; rw [hMem4]
  rw [hm4, hPC, fetch_result] at hok
  cases hok
  rw [hPC] at hF
  obtain ⟨_, _, _, hStepF, _⟩ := fetchInstr_ok_facts fullInventory (st false) wCfg wAcc H.toS3HypBase
    H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure s4 drawn hreach _ sF hF
  obtain ⟨sX, hmid⟩ := userMid_ok sF .__A64 (CycleL2Sat.Mapped.wordAt false) hStepF
  have hr : ReachExec (st false) sF sX drawn (CycleL2Sat.Mapped.wordAt false) := ⟨s4, hreach, hF, hmid⟩
  have hx := (reachExec_execInv H hr).1
  refine ⟨_, sX, wCfg, gapCtx_of_run H hr [] [] (by simp), ⟨hx, Exception.restore_self _ _⟩, ?_, ?_⟩
  · have h1 : cfgAt sX 0#64 = cfgAt sF 0#64 :=
      ArchFacts.cfgAtControlLocal sF sX _ (agree_transCtl_userMid sF sX _ hStepF hmid)
    have h2 : cfgAt sF 0#64 = cfgAt s4 0#64 :=
      ArchFacts.cfgAtControlLocal s4 sF _ (by rw [hregs]; exact agree_transCtl_fetchRegs s4)
    rw [h1, h2, hCfg4, cfg_eq]
  · have hm : memOf sX = memOf (st false) := by
      unfold memOf
      rw [userMid_mem_eq sF .__A64 _ hStepF hmid, hmem, hMem4]
      rfl
    rw [hm]
    exact start_mapped

end IsaWitness.Chip.GB10.DcMappedSat
