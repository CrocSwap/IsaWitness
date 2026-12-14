/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.Interface.SimdFallthrough
public import IsaWitness.ModelIface.Decode.SimdSegments
public import IsaWitness.ModelIface.Decode.SimdRouting

public section

/-! (D1009) SIMD decode fall-through proofs (ported from v10 `Base.Decode.SimdFallthrough`). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
set_option autoImplicit false

namespace IsaWitness.ModelIface.Decode.SimdFallthrough

private def fallthroughCertified (mask value : BitVec 32) (floor : Option Int) : Bool :=
  catalogData.all (fun segment => skipSegment segment mask value floor [])

private theorem decodeFallthrough {real : Type} [Sail.SailReal real] (pc : Int)
    {word mask value : BitVec 32} (s : State) (floor : Option Int)
    (pinned : word &&& mask = value) (top : word &&& topMask = topMask)
    (lower : FromFloor floor (Register.SEE.get s.regs))
    (certificate : fallthroughCertified mask value floor = true) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      ((do __ArmCertEndOfDecode (); sailThrow (.Error_Undefined ())) : SailM Unit) s := by
  rw [decodeTop pc word top, catalogModel]
  apply runSegments_skip
  intro segment hmem
  obtain ⟨block, inBlocks, rfl⟩ := List.mem_map.mp hmem
  have inRoutes : block.map Arm.route ∈ catalogData := by
    have h1 : block.map Arm.route ∈ catalog := by
      rw [← blocks_routes (real := real) pc word]
      exact List.mem_map.mpr ⟨block, inBlocks, rfl⟩
    exact h1
  exact runSegment_skip block s floor pinned lower [] (fun _ h => by cases h)
    (List.all_eq_true.mp certificate _ inRoutes)

private theorem fallthrough_fcvtzuVector :
    fallthroughCertified 0xbff8fc00#32 0x2f00fc00#32 (some 341) = true := by decide +kernel

private theorem fallthrough_rshrn :
    fallthroughCertified 0xbff8fc00#32 0x0f008c00#32 (some 744) = true := by decide +kernel

private theorem fallthrough_sqrshrnVector :
    fallthroughCertified 0xbff8fc00#32 0x0f009c00#32 (some 920) = true := by decide +kernel

private theorem fallthrough_uqrshrnVector :
    fallthroughCertified 0xbff8fc00#32 0x2f009c00#32 (some 924) = true := by decide +kernel

private theorem fallthrough_sqrshrunVector :
    fallthroughCertified 0xbff8fc00#32 0x2f008c00#32 (some 928) = true := by decide +kernel

theorem facts_pf : Facts where
  decode_fcvtzuVector := fun {_} _ pc {_} s hp hsee =>
    decodeFallthrough pc s (some 341) hp
      (restrictTop hp (by decide) (by decide))
      (fun _ hn => by cases hn; exact hsee) fallthrough_fcvtzuVector
  decode_rshrn := fun {_} _ pc {_} s hp hsee =>
    decodeFallthrough pc s (some 744) hp
      (restrictTop hp (by decide) (by decide))
      (fun _ hn => by cases hn; exact hsee) fallthrough_rshrn
  decode_sqrshrnVector := fun {_} _ pc {_} s hp hsee =>
    decodeFallthrough pc s (some 920) hp
      (restrictTop hp (by decide) (by decide))
      (fun _ hn => by cases hn; exact hsee) fallthrough_sqrshrnVector
  decode_uqrshrnVector := fun {_} _ pc {_} s hp hsee =>
    decodeFallthrough pc s (some 924) hp
      (restrictTop hp (by decide) (by decide))
      (fun _ hn => by cases hn; exact hsee) fallthrough_uqrshrnVector
  decode_sqrshrunVector := fun {_} _ pc {_} s hp hsee =>
    decodeFallthrough pc s (some 928) hp
      (restrictTop hp (by decide) (by decide))
      (fun _ hn => by cases hn; exact hsee) fallthrough_sqrshrunVector

end IsaWitness.ModelIface.Decode.SimdFallthrough
