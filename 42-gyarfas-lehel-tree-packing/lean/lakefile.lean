import Lake
open Lake DSL

package «tree-packing» where

@[default_target]
lean_lib «TreePacking» where
  weakLeanArgs := #["-j1", "-DElab.async=false"]
