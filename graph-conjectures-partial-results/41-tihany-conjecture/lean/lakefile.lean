import Lake
open Lake DSL

package «tihany-conjecture» where

@[default_target]
lean_lib «Tihany» where
  weakLeanArgs := #["-j1", "-DElab.async=false"]
