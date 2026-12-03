import Lake
open Lake DSL

package «inducibility-p4» where

@[default_target]
lean_lib «InducibilityP4» where
  weakLeanArgs := #["-j1", "-DElab.async=false"]
