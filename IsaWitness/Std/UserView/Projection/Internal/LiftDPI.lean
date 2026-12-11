/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.UserView.Liftable
public import IsaWitness.Std.Forms.AddressRelative.Bundle
public import IsaWitness.Std.Forms.AddSubImm.Bundle
public import IsaWitness.Std.Forms.Bitfield.Bundle
public import IsaWitness.Std.Forms.Extract.Bundle
public import IsaWitness.Std.Forms.LogicalImm.Bundle
public import IsaWitness.Std.Forms.MoveWide.Bundle

@[expose] public section

/-! DataProcImm: every generated bundle is liftable under `v1Profile` (kernel-checked). -/
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.UserView.LiftDPI
theorem addressrelative_adrp_liftable : liftable v1Profile IsaWitness.Std.Forms.AddressRelative.Adrp.spec IsaWitness.Std.Forms.AddressRelative.Adrp.effects = true := by decide +kernel
theorem addressrelative_adr_liftable : liftable v1Profile IsaWitness.Std.Forms.AddressRelative.Adr.spec IsaWitness.Std.Forms.AddressRelative.Adr.effects = true := by decide +kernel
theorem addsubimm_adds_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubImm.Adds.spec IsaWitness.Std.Forms.AddSubImm.Adds.effects = true := by decide +kernel
theorem addsubimm_add_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubImm.Add.spec IsaWitness.Std.Forms.AddSubImm.Add.effects = true := by decide +kernel
theorem addsubimm_subs_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubImm.Subs.spec IsaWitness.Std.Forms.AddSubImm.Subs.effects = true := by decide +kernel
theorem addsubimm_sub_liftable : liftable v1Profile IsaWitness.Std.Forms.AddSubImm.Sub.spec IsaWitness.Std.Forms.AddSubImm.Sub.effects = true := by decide +kernel
theorem bitfield_bfm_liftable : liftable v1Profile IsaWitness.Std.Forms.Bitfield.Bfm.spec IsaWitness.Std.Forms.Bitfield.Bfm.effects = true := by decide +kernel
theorem bitfield_sbfm_liftable : liftable v1Profile IsaWitness.Std.Forms.Bitfield.Sbfm.spec IsaWitness.Std.Forms.Bitfield.Sbfm.effects = true := by decide +kernel
theorem bitfield_ubfm_liftable : liftable v1Profile IsaWitness.Std.Forms.Bitfield.Ubfm.spec IsaWitness.Std.Forms.Bitfield.Ubfm.effects = true := by decide +kernel
theorem extract_extr_liftable : liftable v1Profile IsaWitness.Std.Forms.Extract.Extr.spec IsaWitness.Std.Forms.Extract.Extr.effects = true := by decide +kernel
theorem logicalimm_ands_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalImm.Ands.spec IsaWitness.Std.Forms.LogicalImm.Ands.effects = true := by decide +kernel
theorem logicalimm_and_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalImm.And.spec IsaWitness.Std.Forms.LogicalImm.And.effects = true := by decide +kernel
theorem logicalimm_eor_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalImm.Eor.spec IsaWitness.Std.Forms.LogicalImm.Eor.effects = true := by decide +kernel
theorem logicalimm_orr_liftable : liftable v1Profile IsaWitness.Std.Forms.LogicalImm.Orr.spec IsaWitness.Std.Forms.LogicalImm.Orr.effects = true := by decide +kernel
theorem movewide_movk_liftable : liftable v1Profile IsaWitness.Std.Forms.MoveWide.Movk.spec IsaWitness.Std.Forms.MoveWide.Movk.effects = true := by decide +kernel
theorem movewide_movn_liftable : liftable v1Profile IsaWitness.Std.Forms.MoveWide.Movn.spec IsaWitness.Std.Forms.MoveWide.Movn.effects = true := by decide +kernel
end IsaWitness.Std.UserView.LiftDPI
