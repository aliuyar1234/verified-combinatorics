import Lake
open Lake DSL

package «ryser-conjecture» where

@[default_target]
lean_lib «RyserConjecture» where
  -- Parallelize modules in Lake. Generated modules contain thousands of
  -- independent declarations, each of which can otherwise start a thread.
  weakLeanArgs := #["-j1", "-DElab.async=false"]
