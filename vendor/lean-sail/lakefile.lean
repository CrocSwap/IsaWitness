import Lake
open Lake DSL

package «lean-sail» where
  moreLeanArgs := #["-j1", "-M12288"]

@[default_target]
lean_lib Sail where
  roots := #[`Sail]
  globs := #[.one `Sail, .submodules `Sail]

@[default_target]
lean_lib SailTests where
  roots := #[]
  globs := #[.submodules `SailTests]
