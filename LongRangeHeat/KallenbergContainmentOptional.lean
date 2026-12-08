module

public import LongRangeHeat.KallenbergContainmentConvergence
public import LongRangeHeat.KallenbergCriterion

@[expose] public section

/-!
# Path-law convergence from compact containment and optional increments

Finite-horizon compact containment, positive-time finite-dimensional convergence,
and vanishing optional increments imply convergence of càdlàg path laws.
-/

namespace LatticeProb.Cadlag.HalfLine

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- Compact containment and vanishing optional increments imply path-law convergence
when all positive-time finite-dimensional laws converge. -/
theorem tendsto_of_compact_containment_of_optional_increment_of_jointLaw_tendsto_positive
    {E : Type} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure (D E)) (ν : ProbabilityMeasure (D E))
    (hcontain : ∀ (t : Time) (p : ℝ), 0 < p → ∃ S : Set E, IsCompact S ∧ ∀ n,
      (μ n : Measure (D E)) {w | ∃ s ≤ t, w.1 s ∉ S} ≤ ENNReal.ofReal p)
    (hjoint : ∀ (k : ℕ) (ts : Fin k → Time), (∀ i, 0 < ts i) →
      Tendsto (fun n => jointLaw (μ n) ts) atTop (𝓝 (jointLaw ν ts)))
    (hstop : ∀ H : ℝ, 0 < H → ∀ η : ℝ, 0 < η →
      ∀ τ : ℕ → D E → Time, (∀ n, naturalStopping id H (τ n)) →
      ∀ u : ℕ → Time, (∀ n, 0 < u n) → Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => (μ n : Measure (D E))
          {w | η ≤ dist (w.1 (τ n w + u n)) (w.1 (τ n w))}) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) := by
  apply tendsto_of_compact_containment_of_oscillation_partition_of_jointLaw_tendsto_positive
    μ ν hcontain ?_ hjoint
  intro t ht η hη p hp
  obtain ⟨δ, hδ, hbound⟩ := exists_uniform_partition_of_stopping μ hstop t ht hη
    (ENNReal.ofReal_pos.mpr hp)
  exact ⟨δ, hδ, fun n => (hbound n).le⟩

end LatticeProb.Cadlag.HalfLine
