import Lake
open Lake DSL

package «simple-rbr-fri» where
  -- Simple Round-by-Round FRI formalization

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"

@[default_target]
lean_lib «SimpleRbrFri» where
  -- Main FRI library following mathlib conventions
