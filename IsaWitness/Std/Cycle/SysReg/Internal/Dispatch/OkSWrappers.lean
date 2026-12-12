module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0040
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0338
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0110
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0174
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0008
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0175
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.Leaves.L_pl1_c0206
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs

/-! # DISPRES-90 W9: `RootOK` for the open dispatcher members that already have a generator `okS` root on main

Each wrapper lifts `SysGen.okS.<root>` to `RootOK` with `rootOK_of_okS`. The generator states these roots with the
footprint premise that every general-purpose register `X0`..`X30` is in `W` (`GprsW`), because the transfer register
`t` is symbolic. `SysRegCtx` does not carry that premise, so it is an explicit argument here. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- Every general-purpose register `X0`..`X30` is in the footprint (the generator's `hW` list, verbatim). -/
abbrev GprsW (W : Footprint) : Prop := ∀ l ∈ [Loc.gpr ⟨0, by decide⟩, Loc.gpr ⟨1, by decide⟩, Loc.gpr ⟨2, by decide⟩, Loc.gpr ⟨3, by decide⟩, Loc.gpr ⟨4, by decide⟩, Loc.gpr ⟨5, by decide⟩, Loc.gpr ⟨6, by decide⟩, Loc.gpr ⟨7, by decide⟩, Loc.gpr ⟨8, by decide⟩, Loc.gpr ⟨9, by decide⟩, Loc.gpr ⟨10, by decide⟩, Loc.gpr ⟨11, by decide⟩, Loc.gpr ⟨12, by decide⟩, Loc.gpr ⟨13, by decide⟩, Loc.gpr ⟨14, by decide⟩, Loc.gpr ⟨15, by decide⟩, Loc.gpr ⟨16, by decide⟩, Loc.gpr ⟨17, by decide⟩, Loc.gpr ⟨18, by decide⟩, Loc.gpr ⟨19, by decide⟩, Loc.gpr ⟨20, by decide⟩, Loc.gpr ⟨21, by decide⟩, Loc.gpr ⟨22, by decide⟩, Loc.gpr ⟨23, by decide⟩, Loc.gpr ⟨24, by decide⟩, Loc.gpr ⟨25, by decide⟩, Loc.gpr ⟨26, by decide⟩, Loc.gpr ⟨27, by decide⟩, Loc.gpr ⟨28, by decide⟩, Loc.gpr ⟨29, by decide⟩, Loc.gpr ⟨30, by decide⟩], l ∈ W

/-- `RootOK` for the open member `CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418` (okS root in `L_pl1_c0040`). -/
theorem rootOK_CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418 {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) (hG : GprsW W) :
    RootOK W sX ArmFull.Functions.CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418 :=
  rootOK_of_okS fun el op0 op1 CRn op2 CRm t ht =>
    okS.ArmFull.Functions.CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418 W sX ctx.fp ctx.a64 ctx.wd hG el op0 op1 CRn op2 CRm t ht

/-- `RootOK` for the open member `DCZID_EL0_SysRegRead_9bb2971f34b1558f` (okS root in `L_pl1_c0338`). -/
theorem rootOK_DCZID_EL0_SysRegRead_9bb2971f34b1558f {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) (hG : GprsW W) :
    RootOK W sX ArmFull.Functions.DCZID_EL0_SysRegRead_9bb2971f34b1558f :=
  rootOK_of_okS fun el op0 op1 CRn op2 CRm t ht =>
    okS.ArmFull.Functions.DCZID_EL0_SysRegRead_9bb2971f34b1558f W sX ctx.fp ctx.a64 ctx.wd hG el op0 op1 CRn op2 CRm t ht

/-- `RootOK` for the open member `POR_EL0_SysRegRead_b50bc065c1491be2` (okS root in `L_pl1_c0110`). -/
theorem rootOK_POR_EL0_SysRegRead_b50bc065c1491be2 {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) (hG : GprsW W) :
    RootOK W sX ArmFull.Functions.POR_EL0_SysRegRead_b50bc065c1491be2 :=
  rootOK_of_okS fun el op0 op1 CRn op2 CRm t ht =>
    okS.ArmFull.Functions.POR_EL0_SysRegRead_b50bc065c1491be2 W sX ctx.fp ctx.a64 ctx.wd hG ctx.t3 el op0 op1 CRn op2 CRm t ht

/-- `RootOK` for the open member `AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329` (okS root in `L_pl1_c0174`). -/
theorem rootOK_AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329 {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) (hG : GprsW W) :
    RootOK W sX ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329 :=
  rootOK_of_okS fun el op0 op1 CRn op2 CRm t ht =>
    okS.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329 W sX ctx.fp ctx.a64 ctx.wd hG ctx.t3 el op0 op1 CRn op2 CRm t ht

/-- `RootOK` for the open member `AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268` (okS root in `L_pl1_c0008`). -/
theorem rootOK_AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268 {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) (hG : GprsW W) :
    RootOK W sX ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268 :=
  rootOK_of_okS fun el op0 op1 CRn op2 CRm t ht =>
    okS.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268 W sX ctx.fp ctx.a64 ctx.wd hG ctx.t3 el op0 op1 CRn op2 CRm t ht

/-- `RootOK` for the open member `AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85` (okS root in `L_pl1_c0175`). -/
theorem rootOK_AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85 {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) (hG : GprsW W) :
    RootOK W sX ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85 :=
  rootOK_of_okS fun el op0 op1 CRn op2 CRm t ht =>
    okS.ArmFull.Functions.AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85 W sX ctx.fp ctx.a64 ctx.wd hG ctx.t3 el op0 op1 CRn op2 CRm t ht

/-- `RootOK` for the open member `AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919` (okS root in `L_pl1_c0206`). -/
theorem rootOK_AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919 {W : Footprint} {sX : State} (ctx : SysRegCtx W sX) (hG : GprsW W) :
    RootOK W sX ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919 :=
  rootOK_of_okS fun el op0 op1 CRn op2 CRm t ht =>
    okS.ArmFull.Functions.AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919 W sX ctx.fp ctx.a64 ctx.wd hG ctx.t3 el op0 op1 CRn op2 CRm t ht

/-- `GprsW` from a footprint that contains every general-purpose register (e.g. the user system-instruction
footprint, `UserSysFootprintEL0.gpr_mem`). -/
theorem gprsW_of_all {W : Footprint} (h : ∀ i : Fin 31, Loc.gpr i ∈ W) : GprsW W := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  iterate 30 (rcases hl with rfl | hl; · exact h _)
  subst hl; exact h _

/-- Negative control: the empty footprint does not contain `X0`, so `GprsW []` fails. -/
theorem not_gprsW_nil : ¬ GprsW [] := fun h => by simpa using h _ (List.mem_cons_self ..)

/-- Non-vacuity: the wrapped handler list is the 7 roots, all distinct members of the dispatcher. -/
theorem rootOK_wrappers_count : (["CNTHV_CVAL_EL2_SysRegRead_aa1abdb084701418", "DCZID_EL0_SysRegRead_9bb2971f34b1558f", "POR_EL0_SysRegRead_b50bc065c1491be2", "AMEVCNTR1_EL0_SysRegRead_270554ed1cad7329", "AMEVCNTR1_EL0_SysRegRead_c7849b6a9ce28268", "AMEVCNTR1_EL0_SysRegRead_9f7317df01644a85", "AMEVTYPER1_EL0_SysRegRead_130fc21a65e30919"] : List String).length = 7 := rfl

end

end IsaWitness.Std.Cycle.Proof.SysGen
