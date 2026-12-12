/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Choose
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.WinnerCorrect

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace Bridge

theorem choose_correct (real : Type) [SailReal real] (w : BitVec 32) (g : Group)
    (s : SequentialState Regs oracleChoiceSource) :
    resolve real w g s = execute (choose real w (Register.SEE.get s.regs) g) s := by
  cases g with
  | reserved =>
    simp only [resolve, choose]
    cases reservedHit w (Register.SEE.get s.regs) <;> rfl
  | unallocated1 | unallocated2 => rfl
  | loadStore => exact winner_correct (load8Sites w) [
      load0Sites w,
      load1Sites w,
      load2Sites w,
      load3Sites w,
      load4Sites w,
      load5Sites w,
      load6Sites w,
      load7Sites w] s
  | sme => exact winner_correct (sMESeg16Sites real w) [
      sMESeg0Sites w,
      sMESeg1Sites real w,
      sMESeg2Sites w,
      sMESeg3Sites w,
      sMESeg4Sites w,
      sMESeg5Sites real w,
      sMESeg6Sites real w,
      sMESeg7Sites real w,
      sMESeg8Sites real w,
      sMESeg9Sites w,
      sMESeg10Sites w,
      sMESeg11Sites w,
      sMESeg12Sites w,
      sMESeg13Sites w,
      sMESeg14Sites w,
      sMESeg15Sites real w] s
  | sve => exact winner_correct (sVESeg28Sites w) [
      sVESeg0Sites real w,
      sVESeg1Sites real w,
      sVESeg2Sites real w,
      sVESeg3Sites real w,
      sVESeg4Sites real w,
      sVESeg5Sites w,
      sVESeg6Sites w,
      sVESeg7Sites w,
      sVESeg8Sites w,
      sVESeg9Sites w,
      sVESeg10Sites real w,
      sVESeg11Sites w,
      sVESeg12Sites w,
      sVESeg13Sites w,
      sVESeg14Sites w,
      sVESeg15Sites w,
      sVESeg16Sites w,
      sVESeg17Sites real w,
      sVESeg18Sites w,
      sVESeg19Sites w,
      sVESeg20Sites w,
      sVESeg21Sites w,
      sVESeg22Sites w,
      sVESeg23Sites w,
      sVESeg24Sites w,
      sVESeg25Sites w,
      sVESeg26Sites w,
      sVESeg27Sites w] s
  | dataProcFPSIMD => exact winner_correct (dataProcFPSIMDSeg15Sites w) [
      dataProcFPSIMDSeg0Sites real w,
      dataProcFPSIMDSeg1Sites real w,
      dataProcFPSIMDSeg2Sites real w,
      dataProcFPSIMDSeg3Sites real w,
      dataProcFPSIMDSeg4Sites real w,
      dataProcFPSIMDSeg5Sites real w,
      dataProcFPSIMDSeg6Sites real w,
      dataProcFPSIMDSeg7Sites real w,
      dataProcFPSIMDSeg8Sites real w,
      dataProcFPSIMDSeg9Sites real w,
      dataProcFPSIMDSeg10Sites w,
      dataProcFPSIMDSeg11Sites w,
      dataProcFPSIMDSeg12Sites w,
      dataProcFPSIMDSeg13Sites w,
      dataProcFPSIMDSeg14Sites real w] s
  | dataProcImm => exact winner_correct (immSites w) [] s
  | dataProcReg => exact winner_correct (dataProcRegSites real w) [] s
  | branchExcSys => exact winner_correct (branchExcSysSites w) [] s

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
