import Lake
open Lake DSL

package «erdos-nesetril-delta4» where

@[default_target]
lean_lib «ErdosNesetril» where
  weakLeanArgs := #["-j1", "-DElab.async=false"]
