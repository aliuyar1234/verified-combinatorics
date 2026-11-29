import Lake
open Lake DSL

package «tuza-split-graphs» where

@[default_target]
lean_lib «TuzaSplit» where
  weakLeanArgs := #["-j1", "-DElab.async=false"]
