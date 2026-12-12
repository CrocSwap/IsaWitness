/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloStageOneFrame
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveRetiredPc
public import IsaWitness.Chip.GB10.SveReachedPc
public import IsaWitness.Chip.GB10.SveRetiredFlags
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Whilelo IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Translate
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- At all four WHILELO sites a user-mode return advances PC, sets NZCV,
and writes one predicate using the initial operands. The only memory update
is the one performed by instruction translation. -/
public theorem gb10_whilelo_stage_one_cycle {real : Type} [SailReal real]
    {base : Nat} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} (rn : BitVec 5) (pd : BitVec 4)
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : ((s.regs._PC.toNat - base = 0xa1b98 ∨ s.regs._PC.toNat - base = 0xa1c98) ∧
        w = 0x25221fe0#32 ∧ rn = 31 ∧ pd = 0) ∨
      ((s.regs._PC.toNat - base = 0xa1b9c ∨ s.regs._PC.toNat - base = 0xa1c9c) ∧
        w = 0x25221cc1#32 ∧ rn = 6 ∧ pd = 1))
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    let i := destination ⟨0,2,1,rn,pd⟩
    let n := (SimdLength.lengthAt s.regs).toNat / 8
    let lhs := operand 64 rn s.regs
    let rhs := operand 64 2 s.regs
    let nz := flags (Sail.BitVec.castWidth (Ones (n := n))) (generate n 1 lhs rhs (0 : BitVec n)) 8
    let ps := (Forms.AddSubImm.setNZCV nz s.regs).PSTATE
    final.regs._PC = s.regs._PC + 4#64 ∧ final.regs.gpr = s.regs.gpr ∧ final.regs._Z = s.regs._Z ∧
    (∃ value, final.regs._P = s.regs._P.set i value) ∧
    (∀ j : Nat, j < n → j < 256 → final.regs._P[i].getLsbD j = decide (lhs.toNat + j < rhs.toNat)) ∧
    (final.regs.PSTATE.N,final.regs.PSTATE.Z,final.regs.PSTATE.C,final.regs.PSTATE.V) =
      (ps.N,ps.Z,ps.C,ps.V) ∧
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      final.mem = applyUpdate c.ee s.mem u := by
  obtain ⟨_,_,_,sX,reach,_,t,_,hDec,hPmu,hEnd,live,gpr,pred,vec,memory,_⟩ :=
    gb10_sve_stage_one_frame (base := base) (k := whileloKey) H matched aligned view
      (by
        rcases site with ⟨a|a,rfl,_,_⟩ | ⟨a|a,rfl,_,_⟩ <;> rw [a] <;> simp) ok user
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready whilelo (by decide +kernel) rfl H reach
  have word : encode ⟨0,2,1,rn,pd⟩ = w := by
    rcases site with ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩ <;> decide +kernel
  rw [← word] at hDec
  obtain ⟨⟨value,regs⟩,memT,_,bits⟩ := gb10_whilelo_stage_one_effect rn 2 pd sX ready phase
    inv.1.1.2.1.2 (sve_fetch_match H reach matched) t hDec
  obtain ⟨pc,branch⟩ := sve_reached_pc H reach
  have hBranch : t.regs.__BranchTaken = false := by rw [regs]; exact branch
  have enc : ThisInstrA64 t.regs := by
    rw [regs,thisInstrA64_iff]
    exact thisInstrA64_iff.mp inv.1.1.2.1.2
  obtain ⟨⟨pa,u,tr,memX⟩,gx,px,zx⟩ := sve_stage_one_entry H reach aligned view
  have op (r : BitVec 5) : operand 64 r sX.regs = operand 64 r s.regs := by simp only [operand,gx]
  have vl := SveFetchExample.length_frame H reach
  rw [vl,op,op] at regs bits
  obtain ⟨hn,hz,hc,hv⟩ := sve_retired_flags live hPmu hEnd
  refine ⟨?_,?_,?_,⟨value,?_⟩,?_,?_,pa,u,tr,memory.trans (memT.trans memX)⟩
  · rw [sve_retired_pc live enc hBranch hPmu hEnd,regs]
    exact congrArg (fun v : BitVec 64 => v + 4#64) pc
  · rw [gpr,regs]; exact gx
  · rw [vec,regs]; exact zx
  · rw [pred,regs,← px]; rfl
  · rw [pred]; exact bits
  · rw [hn,hz,hc,hv,regs]; rfl

end IsaWitness.Chip.GB10
