/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiActiveNext
public import IsaWitness.Chip.GB10.St1bBiActiveNext
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Forms.Sve.Bytes.Read

namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

/-- Two independent mapped cycles share the entire input register file.
Their instruction words occupy different memory images. -/
public theorem sve_byte_pair :
    ∃ (l lF lX s sF sX : State) (dl ds : __InstrEnc × BitVec 32) (value : BitVec 8),
      l.regs = s.regs ∧ l.regs._PC = 0#64 ∧ l.regs.gpr[1] = 0#64 ∧
      pValue 0 16 l.regs = 1#16 ∧ SimdLength.lengthAt l.regs = 128 ∧
      fetchWord? l l.regs._PC = some 0xa400a020#32 ∧ fetchWord? s s.regs._PC = some 0xe400e000#32 ∧
      ReachExec l lF lX dl 0xa400a020#32 ∧ ReachExec s sF sX ds 0xe400e000#32 ∧
      lX.mem.get? 0x20000 = some value ∧ zValue 0 8 sX.regs = 123#8 ∧
      ∀ (real : Type) [SailReal real], ∃ lEnd sEnd,
        (__TopLevel (real := real) () : SailM Unit) l = .ok () lEnd ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () sEnd ∧
        lEnd.regs._PC = 4#64 ∧ sEnd.regs._PC = 4#64 ∧
        SimdReg.readV 0 8 lEnd.regs = value ∧ sEnd.mem.get? 0x20000 = some 123#8 := by
  obtain ⟨l,lF,lX,_,_,_,dl,_,value,_,_,_,_,_,li,pc,viewL,rl,read,load⟩ := ld1bBi_active_next
  obtain ⟨s,sF,sX,_,_,_,ds,_,_,_,_,_,_,si,_,viewS,rs,byte,store⟩ := st1bBi_active_next
  refine ⟨l,lF,lX,s,sF,sX,dl,ds,value,li.trans si.symm,pc,?_,?_,?_,viewL,viewS,rl,rs,read,byte,?_⟩
  · rw [li]; rfl
  · rw [li]; rfl
  · rw [li]; decide +kernel
  intro real _
  obtain ⟨_,_,lEnd,_,_,lpc,ltop,low⟩ := load real
  obtain ⟨_,_,sEnd,_,_,spc,stop,_,written⟩ := store real
  exact ⟨lEnd,sEnd,ltop,stop,lpc,spc,low,by rwa [byte] at written⟩

end IsaWitness.Chip.GB10
