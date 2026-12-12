/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.Ld1bRegistryInv
public import IsaWitness.Chip.GB10.St1bBiDecodeOutcome
public import IsaWitness.Chip.GB10.SveSelectedWord
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs
public import IsaWitness.Chip.GB10.CycleWitness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady

import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength


open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW


public theorem st1bBi_sparse_reads (m : BitVec 16) (b : BitVec 64) (z : BitVec 128) (r : Regs) :
    let x : Fields := ⟨0,0,0,0,0⟩
    let regs := Ld1bRegistry.regsAt m b (-1) (some (z.zeroExtend 2048)) r
    base x.rn regs = b ∧ pValue (pg x) 16 regs = m ∧ zValue (zt x) 128 regs = z := by
  intro x regs
  have ptr : base x.rn regs = b := by
    change ((r.gpr.set 0 b)[0]?).getD 0 = b
    simp
  have src : zValue (zt x) 128 regs = z := by
    have get : regs._Z[zt x] = z.zeroExtend 2048 := by
      change (r._Z.set (0 : Fin 32) (z.zeroExtend 2048))[0] = _
      simp
    unfold zValue
    rw [get]
    change Sail.BitVec.castWidth (Sail.BitVec.extractLsb (z.zeroExtend 2048) 127 0) = z
    simp [Sail.BitVec.castWidth,Sail.BitVec.extractLsb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb] <;> omega
  have pm : pValue (pg x) 16 regs = m := by
    have get : regs._P[pg x] = m.zeroExtend 256 := by
      change (r._P.set (0 : Fin 16) (m.zeroExtend 256))[0] = _
      simp
    unfold pValue
    rw [get]
    change Sail.BitVec.castWidth (Sail.BitVec.extractLsb (m.zeroExtend 256) 15 0) = m
    simp [Sail.BitVec.castWidth,Sail.BitVec.extractLsb]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb] <;> omega
  exact ⟨ptr,pm,src⟩

end IsaWitness.Chip.GB10
