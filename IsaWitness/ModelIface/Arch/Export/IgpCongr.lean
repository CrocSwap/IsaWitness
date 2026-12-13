/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr
public section
/-!
# IsaWitness.ModelIface.Arch.Export.IgpCongr

[X], D875: ships the `Arch.Translate.Internal.IgpCongr` chain (parameterised by `OpenIgp`) so its
modules are in the shipped cone (C14) while downstream consumers (`L2.Igp`, `TopAddr`,
`TranslateFault`) are wired onto `OpenIgp`.
-/
end
