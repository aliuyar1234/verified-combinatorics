import Lake
open Lake DSL

package «reed-triangle-free» where

@[default_target]
lean_lib «ReedTriangleFree» where
  weakLeanArgs := #["-j1", "-DElab.async=false"]
