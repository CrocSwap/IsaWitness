/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.IntegerPac.Pacga
public import IsaWitness.Std.Forms.IntegerPac.Xpac
public import IsaWitness.Std.Forms.System.PaciaHint
public import IsaWitness.Std.Forms.System.PacibHint
public import IsaWitness.Std.Forms.System.XpacHint
public import IsaWitness.Std.UserView.ProjectedForm
public import IsaWitness.Std.Forms.IntegerPac.Pacia
public import IsaWitness.Std.Forms.IntegerPac.Pacib
public import IsaWitness.Std.Forms.IntegerPac.Pacda
public import IsaWitness.Std.Forms.IntegerPac.Pacdb
public import IsaWitness.Std.Forms.IntegerPac.Autia
public import IsaWitness.Std.Forms.IntegerPac.Autib
public import IsaWitness.Std.Forms.IntegerPac.Autda
public import IsaWitness.Std.Forms.IntegerPac.Autdb

@[expose] public section

open IsaWitness.Std.UserView
set_option autoImplicit false

theorem IsaWitness.Std.Forms.IntegerPac.Pacia.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.IntegerPac.Pacia.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.IntegerPac.Pacia.witness.spec IsaWitness.Std.Forms.IntegerPac.Pacia.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.IntegerPac.Pacib.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.IntegerPac.Pacib.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.IntegerPac.Pacib.witness.spec IsaWitness.Std.Forms.IntegerPac.Pacib.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.IntegerPac.Pacda.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.IntegerPac.Pacda.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.IntegerPac.Pacda.witness.spec IsaWitness.Std.Forms.IntegerPac.Pacda.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.IntegerPac.Pacdb.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.IntegerPac.Pacdb.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.IntegerPac.Pacdb.witness.spec IsaWitness.Std.Forms.IntegerPac.Pacdb.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.IntegerPac.Autia.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.IntegerPac.Autia.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.IntegerPac.Autia.witness.spec IsaWitness.Std.Forms.IntegerPac.Autia.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.IntegerPac.Autib.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.IntegerPac.Autib.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.IntegerPac.Autib.witness.spec IsaWitness.Std.Forms.IntegerPac.Autib.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.IntegerPac.Autda.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.IntegerPac.Autda.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.IntegerPac.Autda.witness.spec IsaWitness.Std.Forms.IntegerPac.Autda.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.IntegerPac.Autdb.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.IntegerPac.Autdb.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.IntegerPac.Autdb.witness.spec IsaWitness.Std.Forms.IntegerPac.Autdb.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.IntegerPac.Pacga.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.IntegerPac.Pacga.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.IntegerPac.Pacga.witness.spec IsaWitness.Std.Forms.IntegerPac.Pacga.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.IntegerPac.Xpac.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.IntegerPac.Xpac.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.IntegerPac.Xpac.witness.spec IsaWitness.Std.Forms.IntegerPac.Xpac.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.XpacHint.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.System.XpacHint.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.XpacHint.witness.spec IsaWitness.Std.Forms.System.XpacHint.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.PaciaHint.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.System.PaciaHint.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.PaciaHint.witness.spec IsaWitness.Std.Forms.System.PaciaHint.witness.effects (by decide +kernel)

theorem IsaWitness.Std.Forms.System.PacibHint.projStep : ProjectedForm v1Profile IsaWitness.Std.Forms.System.PacibHint.witness.spec :=
  @liftable_projStep v1Profile _ IsaWitness.Std.Forms.System.PacibHint.witness.spec IsaWitness.Std.Forms.System.PacibHint.witness.effects (by decide +kernel)

end
