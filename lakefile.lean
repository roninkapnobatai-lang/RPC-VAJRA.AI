import Lake
open Lake DSL

package «recursive-omega-hopf» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.14.0"

lean_lib «RecursiveOmegaHopfMaster»

lean_lib «RecursiveOmegaHopfMap»
