import Lake

open Lake DSL

package «longRange» where

require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @
    "4813e841be22ce80bb1ad2d24ba606a63eb98b8a"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "065356127b1dc0016f66b7283ce0ce2c4055aa55"

@[default_target]
lean_lib «LongRange» where
  globs := #[.andSubmodules `LongRange]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

/-- The heat-kernel version: quantitative homogenization of the heat equation and the annealed
invariance principle. -/
@[default_target]
lean_lib «LongRangeHeat» where
  globs := #[.andSubmodules `LongRangeHeat]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

lean_lib «LongRangeAudit» where
  globs := #[.submodules `LongRangeAudit]
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]
