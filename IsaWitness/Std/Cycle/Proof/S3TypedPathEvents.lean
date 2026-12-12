module
public import IsaWitness.Std.Cycle.Proof.S3TypedPath
public import IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

/-- Each successful typed prefix only appends events, including both monitor operations. -/
public theorem Path.events {W : Footprint} {sX s t : State} (p : Path W s t)
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s) : EventsPrefix s t := by
  induction p with
  | refl => exact .refl _
  | trans p _ i j => exact (i inv).trans (j (p.exec hw ha ram mem inv).1)
  | pure h _ | user h _ _ _ _ _ _ _ | see h _ _ _ => exact .of_eq h.events
  | setExclusive w mon r => exact (setExclusive_exec hw hw.2.1 mon ha ram mem inv w r).2.1
  | exclusivePass w r => exact (exclusivePass_exec hw ha ram mem inv w r).2.1
  | read a _ _ _ _ r => exact (a.read_bytes ram mem host wb inv r).1
  | write a _ _ _ _ r => exact (a.write_bytes ram mem host wb inv r).1

end IsaWitness.Std.Leak.TypedMem
