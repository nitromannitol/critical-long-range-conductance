import Lake

open Lake DSL

package «longRange» where

require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @
    "c6c44103442a75fd44f3e40f4695c0391bf953c6"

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
