module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun

/-!
# DISPRES-90 W8: EL0 software-increment access off at every state (decision 316)

`PerfSwOffAt W sX`: `PMUSERENR_EL0.SW = 0` at each `ExecInvW W sX` state, the per-state form of decision 316's
start-state atom (`PmuSwCfgAtStart`, `pmuSwAtom := .sys64 .PMUSERENR_EL0 1 1 0#1`). Linux writes `PMUSERENR_EL0`
as `0` or `ER | CR` only, so `SW` is `0`. `PerfUserAccessOff` (mask `0x3D`) leaves `SW` (bit 1) free; with `SW = 1`
an EL0 `MSR PMSWINC_EL0` is permitted. Bridge: `perfSwOffAt_of_start`, as `perfOffAt_of_start`.
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-- (decision 316) `PMUSERENR_EL0.SW = 0` at each `ExecInvW W sX` state. -/
def PerfSwOffAt (W : Footprint) (sX : State) : Prop :=
  ∀ u : State, ExecInvW W sX u → _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get u.regs) = 0#1

/-- Bridge from the start state: EL0 footprints never contain `PMUSERENR_EL0`, so `ExecInvW`'s restore agreement
keeps the start state's `SW` bit. -/
theorem perfSwOffAt_of_start {W : Footprint} {sX : State}
    (hP : _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get sX.regs) = 0#1)
    (hW : ∀ l ∈ W, LocAlg.overlap (.bBitVec_64 .PMUSERENR_EL0) l = false) : PerfSwOffAt W sX := fun u hu => by
  have e : Loc.copy (.bBitVec_64 .PMUSERENR_EL0) u.regs sX.regs = sX.regs := by
    calc Loc.copy (.bBitVec_64 .PMUSERENR_EL0) u.regs sX.regs
        = Loc.copy (.bBitVec_64 .PMUSERENR_EL0) u.regs (Footprint.restore W sX.regs u.regs) := by rw [hu.2]
      _ = Footprint.restore W sX.regs (Loc.copy (.bBitVec_64 .PMUSERENR_EL0) u.regs u.regs) :=
          LocAlg.copy_restore_comm hW _ _ _
      _ = sX.regs := by rw [LocAlg.copy_self, hu.2]
  have w : u.regs.bank_BitVec_64 .PMUSERENR_EL0 = sX.regs.bank_BitVec_64 .PMUSERENR_EL0 := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .PMUSERENR_EL0) e
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at this
    exact this
  simp only [Register.PMUSERENR_EL0, Regs.ref_BitVec_64] at hP ⊢
  rw [w]; exact hP

/-- Satisfiability witness: with the empty footprint, a state with `SW = 0` has `PerfSwOffAt` (here the all-zero
`PMUSERENR_EL0` of the default register file's start, given as a hypothesis-free instance of the bridge). -/
theorem perfSwOffAt_sat (sX : State)
    (hP : _get_PMUSERENR_EL0_Type_SW (Register.PMUSERENR_EL0.get sX.regs) = 0#1) : PerfSwOffAt [] sX :=
  perfSwOffAt_of_start hP (fun _ h => nomatch h)

end IsaWitness.Std.Cycle.Proof.SysGen
