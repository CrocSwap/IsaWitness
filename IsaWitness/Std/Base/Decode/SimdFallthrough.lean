/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.SimdSegments
import all IsaWitness.Std.Base.Decode.SimdSegments.Defs

/-!
# SIMD decode fall-through

When every route of every SIMD segment is skipped on a cube (`word &&& mask = value`), either because its guard
rejects the cube or because its `SEE` index is at or below a floor the current `SEE` has reached, then `__DecodeA64` runs the
group's final clause, `__ArmCertEndOfDecode (); sailThrow (Error_Undefined ())` (`terminalFallback`). The skip
condition is the decidable `catalog` certificate `fallthroughCertified`.

Instances: the `asimdimm` re-decode (after `Error_See "asimdimm"`, raised at `immh = 0`) of the vector shift-narrow
and fixed-point conversion forms whose `immh = 0` words have no allocated modified-immediate encoding.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode.SimdRouting

namespace IsaWitness.Std.Decode.SimdSegments
set_option autoImplicit false

public section

/-- Every route of `catalog` is skipped on the cube `mask`/`value` above `floor`. -/
@[expose] def fallthroughCertified (mask value : BitVec 32) (floor : Option Int) : Bool :=
  catalog.all (fun segment => skipSegment segment mask value floor [])

/-- **SIMD fall-through.** On a certified cube, `__DecodeA64` is `EndOfDecode` then `Error_Undefined`. -/
theorem decodeFallthrough {real : Type} [Sail.SailReal real] (pc : Int) {word mask value : BitVec 32}
    (s : State) (floor : Option Int) (pinned : word &&& mask = value) (top : word &&& topMask = topMask)
    (lower : FromFloor floor (Register.SEE.get s.regs))
    (certificate : fallthroughCertified mask value floor = true) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s := by
  rw [decodeTop pc word top, catalogModel]
  apply runSegments_skip
  intro segment hmem
  obtain ⟨block, inBlocks, rfl⟩ := List.mem_map.mp hmem
  have inRoutes : block.map Arm.route ∈ catalog := by
    rw [← blocks_routes (real := real) pc word]
    exact List.mem_map.mpr ⟨block, inBlocks, rfl⟩
  exact runSegment_skip block s floor pinned lower [] (fun _ h => by cases h)
    (List.all_eq_true.mp certificate _ inRoutes)

/-! ## `asimdimm` re-decode: no target (cube of the raiser with `immh = 0`, floor = the raiser's `SEE` index) -/

theorem fallthrough_fcvtzuVector : fallthroughCertified 0xbff8fc00#32 0x2f00fc00#32 (some 341) = true := by
  decide +kernel
theorem fallthrough_rshrn : fallthroughCertified 0xbff8fc00#32 0x0f008c00#32 (some 744) = true := by
  decide +kernel
theorem fallthrough_sqrshrnVector : fallthroughCertified 0xbff8fc00#32 0x0f009c00#32 (some 920) = true := by
  decide +kernel
theorem fallthrough_uqrshrnVector : fallthroughCertified 0xbff8fc00#32 0x2f009c00#32 (some 924) = true := by
  decide +kernel
theorem fallthrough_sqrshrunVector : fallthroughCertified 0xbff8fc00#32 0x2f008c00#32 (some 928) = true := by
  decide +kernel

end

end IsaWitness.Std.Decode.SimdSegments
