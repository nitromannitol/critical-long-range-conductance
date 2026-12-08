module

public import LongRangeHeat.KallenbergContainmentTight
public import LongRangeHeat.KallenbergContinuity
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

/-!
# Path-law convergence from compact containment

Compact containment, uniform oscillation partitions, and convergence of
positive-time joint laws imply weak convergence of càdlàg path laws.
-/

namespace LatticeProb.Cadlag.HalfLine

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- Compact containment and uniform oscillation partitions give weak convergence
when all positive-time joint laws converge. -/
theorem tendsto_of_compact_containment_of_oscillation_partition_of_jointLaw_tendsto_positive
    {E : Type} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure (D E)) (ν : ProbabilityMeasure (D E))
    (hcontain : ∀ (t : Time) (p : ℝ), 0 < p → ∃ S : Set E, IsCompact S ∧ ∀ n,
      (μ n : Measure (D E)) {w | ∃ s ≤ t, w.1 s ∉ S} ≤ ENNReal.ofReal p)
    (hpart : ∀ (t : Time), 0 < t → ∀ (η : ℝ), 0 < η → ∀ (p : ℝ), 0 < p →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n,
        (μ n : Measure (D E)) {w | ¬ HasOscillationPartition w t δ η} ≤ ENNReal.ofReal p)
    (hjoint : ∀ (k : ℕ) (ts : Fin k → Time), (∀ i, 0 < ts i) →
      Tendsto (fun n => jointLaw (μ n) ts) atTop (𝓝 (jointLaw ν ts))) :
    Tendsto μ atTop (𝓝 ν) := by
  have htight := isTightMeasureSet_of_compact_containment_of_oscillation_partition
    μ hcontain hpart
  have hcompact : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext ρ
    simp only [mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨ξ, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, rfl⟩
  exact tendsto_of_compact_of_jointLaw_tendsto_positive hcompact hjoint

end LatticeProb.Cadlag.HalfLine
