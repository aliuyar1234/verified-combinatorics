import Lake
open Lake DSL

package «ryser-nonintersecting» where

@[default_target]
lean_lib «RyserNonIntersecting» where
  weakLeanArgs := #["-j1", "-DElab.async=false"]
