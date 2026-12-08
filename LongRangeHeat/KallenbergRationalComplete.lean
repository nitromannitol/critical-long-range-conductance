module

public import LongRangeHeat.KallenbergDenseComplete
public import LongRangeHeat.KallenbergRationalFdd

@[expose] public section

/-!
# Rational-time convergence on complete state spaces

Ordered rational-time finite-dimensional convergence and vanishing optional increments imply
weak convergence of càdlàg path laws over a complete separable metric space.
-/

namespace LatticeProb.Cadlag.HalfLine

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-- Ordered rational-time finite-dimensional convergence and vanishing increments at bounded
natural stopping times imply weak convergence on the half-line Skorokhod space. -/
theorem tendsto_of_ordered_rational_fdd_of_optional_increment_of_complete
    {E : Type} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure (D E)) (ν : ProbabilityMeasure (D E))
    (hfdd : ∀ (k : ℕ), 0 < k → ∀ (ts : Fin k → Time), StrictMono ts →
      (∀ i, ∃ q : ℚ, (ts i : ℝ) = q) →
      Tendsto (fun n => jointLaw (μ n) ts) atTop (𝓝 (jointLaw ν ts)))
    (hstop : ∀ H : ℝ, 0 < H → ∀ η : ℝ, 0 < η →
      ∀ τ : ℕ → D E → Time, (∀ n, naturalStopping id H (τ n)) →
      ∀ u : ℕ → Time, (∀ n, 0 < u n) → Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => (μ n : Measure (D E))
          {w | η ≤ dist (w.1 (τ n w + u n)) (w.1 (τ n w))}) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) :=
  tendsto_of_dense_fdd_of_optional_increment_of_complete μ ν
    {t : Time | ∃ q : ℚ, (t : ℝ) = q} LongRangeHeat.dense_rational_times
    (fun _ ts hts => LongRangeHeat.tendsto_jointLaw_of_ordered_rational μ ν hfdd ts hts) hstop

end LatticeProb.Cadlag.HalfLine
