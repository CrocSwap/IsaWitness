module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.AutoGenNI
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.OpenAssembly
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.ReadAssembly
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.AutoGen
public import IsaWitness.Std.Cycle.Proof.S3SysRegCtxGap
public import IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3SysRegClose
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.UnallocNoImpDef

/-!
# W11: the closed dispatch fact from its parts

`sysRegDispatchClosedPt_of_parts` proves surge-program-a's land interface `SysRegDispatchClosedPt` (decisions 329/331/332)
from exactly two named inputs; everything else is wired here:

* `hRoots`: the open handlers (`OpenRootsOK`, assembled per handler by `openRootsOK_of_roots` from the owners' root lemmas);
* `hWrap`: both wrappers (W2 read, W3 write) on the V2 scope, given the dispatcher (`SysRegDispatchOKV2` itself).

The dispatcher (`autoGenReadNI` / `autoGenWriteNI`), its context (`sysRegCtx_of_gapCtx`, W4 with `SpmOffAt`) and the
unallocated fallback outside the IMPDEF space (`unallocOKNoImpDef_of_ctx`, W9) are discharged here. The inputs still open at final
assembly are the exact residual of dispRes.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The context every part may use: the `SysRegDispatchClosedPt` hypotheses at one gap. -/
structure DispPt (W : Footprint) (sX : IsaWitness.Std.State) : Prop where
  gap : GapCtx W sX
  fp : WriteFpOK W
  wd : W.Pairwise Exception.Disj
  a64 : sX.regs.PSTATE.nRW = 0#1
  spm : SysGen.SpmOffAt W sX
  pmuSw : PmuSwOffAt W sX
  noPie : featureAt sX.regs .FEAT_S1PIE = false
  noPoe : featureAt sX.regs .FEAT_S1POE = false
  tdcc : tdccAtom.holds sX.regs = true

/-- W2 + W3's obligation: both wrappers on the V2 encoding scope, given the dispatcher outside the IMPDEF space as `hAGr` / `hAGw`.
Stated through `SysRegDispatchOKV2` itself so that the scope (decisions 320/322/332/335) is whatever surge-program-a publishes. -/
abbrev WrapOK : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, DispPt W sX → SysGen.SysRegCtx W sX →
    (∀ el op0 op1 CRn op2 CRm t, 0 ≤ t ∧ t ≤ 31 → SysGen.NotImpDefEnc op0 CRn →
      SysGen.GT W sX (AArch64_AutoGen_SysRegRead el op0 op1 CRn op2 CRm t)) →
    (∀ el op0 op1 CRn op2 CRm t, 0 ≤ t ∧ t ≤ 31 → SysGen.NotImpDefEnc op0 CRn →
      SysGen.GT W sX (AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t)) →
    SysRegDispatchOKV2 W sX

/-- The open handlers' obligation (per handler: `openRootsOK_of_roots`). -/
abbrev OpenRootsPt : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, DispPt W sX → SysGen.OpenRootsOK W sX

theorem sysRegDispatchClosedPt_of_parts (hRoots : OpenRootsPt) (hWrap : WrapOK) :
    SysRegDispatchClosedPt := by
  intro W sX hC hFp hD ha64 hspm hpmu hpie hpoe htdcc
  have P : DispPt W sX := ⟨hC, hFp, hD, ha64, hspm, hpmu, hpie, hpoe, htdcc⟩
  have ctx : SysGen.SysRegCtx W sX := SysGen.sysRegCtx_of_gapCtx hC hFp hD ha64 hspm
  have hOpen := hRoots P
  have hU := SysGen.unallocOKNoImpDef_of_ctx ctx
  exact hWrap P ctx (fun el op0 op1 CRn op2 CRm t ht hni => SysGen.autoGenReadNI ctx hOpen hU el op0 op1 CRn op2 CRm t ht hni)
    (fun el op0 op1 CRn op2 CRm t ht hni => SysGen.autoGenWriteNI ctx hOpen hU el op0 op1 CRn op2 CRm t ht hni)


/-- W2's wrapper fact in the per-encoding form the case lemmas take (`hAG` narrowed to the instance encoding, as pipeline's
`wrapWrite_assembled`); the V2 range and IMPDEF hypotheses are available to the case split. -/
abbrev ReadCaseOK : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, DispPt W sX → SysGen.SysRegCtx W sX →
    ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 → NotImpDefEnc op0 crn →
      (∀ el : BitVec 2, SysGen.GT W sX (AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0) (integer_subrange op1 2 0)
        (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t)) →
      SysGT W sX (AArch64_SysRegRead op0 op1 crn crm op2 t)

/-- W3's wrapper fact in the same per-encoding form, on the V2 write scope. -/
abbrev WriteCaseOK : Prop :=
  ∀ {W : Footprint} {sX : IsaWitness.Std.State}, DispPt W sX → SysGen.SysRegCtx W sX →
    ∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 → NotImpDefEnc op0 crn →
      NotPmuTempxtEnc op0 op1 crn crm op2 → NotDbgTempxtEnc op0 op1 crn crm op2 → NotGicTempxtEnc op0 op1 crn crm op2 →
      (∀ el : BitVec 2, SysGen.GT W sX (AArch64_AutoGen_SysRegWrite el (integer_subrange op0 1 0) (integer_subrange op1 2 0)
        (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t)) →
      SysGT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t)

/-- The two per-encoding wrapper facts give `WrapOK`: the dispatcher is instantiated at each encoding, outside the IMPDEF space. -/
theorem wrapOK_of_cases (hR : ReadCaseOK) (hW : WriteCaseOK) : WrapOK := by
  intro W sX P ctx hAGr hAGw
  exact ⟨fun op0 op1 crn crm op2 t ht hr hni => hR P ctx op0 op1 crn crm op2 t ht hr hni (fun el => hAGr el _ _ _ _ _ t ht hni),
    fun op0 op1 crn crm op2 t ht hr hni hp hd hg => hW P ctx op0 op1 crn crm op2 t ht hr hni hp hd hg (fun el => hAGw el _ _ _ _ _ t ht hni)⟩

/-- The land interface from the open handlers and the two per-encoding wrapper facts. -/
theorem sysRegDispatchClosedPt_of_cases (hRoots : OpenRootsPt) (hR : ReadCaseOK) (hW : WriteCaseOK) :
    SysRegDispatchClosedPt :=
  sysRegDispatchClosedPt_of_parts hRoots (wrapOK_of_cases hR hW)


/-- W2's case lemmas at every strong context (`SysGen.ReadCases`; build it with `SysGen.readCases_mk` from the merged
`wrapRead_*` lemmas instantiated at `SysGen.sysRegCtx_of_gapCtx`'s fields). -/
abbrev ReadCasesPt : Prop := ∀ {W : Footprint} {sX : IsaWitness.Std.State}, DispPt W sX → SysGen.ReadCases W sX

/-- The read half of the wrapper facts from W2's cases. -/
theorem readCaseOK_of_cases (h : ReadCasesPt) : ReadCaseOK :=
  fun P _ op0 op1 crn crm op2 t ht _ _ hAG => SysGen.wrapRead_of_cases (h P) op0 op1 crn crm op2 t ht hAG

/-- The land interface from the open handlers, W2's cases and the write half. -/
theorem sysRegDispatchClosedPt_of_readCases (hRoots : OpenRootsPt) (hRC : ReadCasesPt) (hW : WriteCaseOK) :
    SysRegDispatchClosedPt :=
  sysRegDispatchClosedPt_of_cases hRoots (readCaseOK_of_cases hRC) hW

end

end IsaWitness.Std.Cycle.Proof
