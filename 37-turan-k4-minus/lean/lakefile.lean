import Lake
open Lake DSL

package «turan-k4-minus» where

@[default_target]
lean_lib «TuranK4Minus» where
  weakLeanArgs := #["-j1", "-DElab.async=false"]
