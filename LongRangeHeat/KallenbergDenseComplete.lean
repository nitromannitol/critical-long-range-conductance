module

public import LongRangeHeat.KallenbergCompleteConvergence
public import LongRangeHeat.KallenbergDenseFdd

@[expose] public section

/-!
# Dense-time convergence on complete state spaces

Finite-dimensional convergence on a dense set and vanishing optional increments imply
weak convergence of càdlàg path laws over a complete separable metric space.
-/

namespace LatticeProb.Cadlag.HalfLine

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-- Dense-time finite-dimensional convergence and vanishing increments at bounded natural
stopping times imply weak convergence on the half-line Skorokhod space. -/
theorem tendsto_of_dense_fdd_of_optional_increment_of_complete
    {E : Type} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure (D E)) (ν : ProbabilityMeasure (D E))
    (S : Set Time) (hS : Dense S)
    (hfdd : ∀ (k : ℕ) (ts : Fin k → Time), (∀ i, ts i ∈ S) →
      Tendsto (fun n => jointLaw (μ n) ts) atTop (𝓝 (jointLaw ν ts)))
    (hstop : ∀ H : ℝ, 0 < H → ∀ η : ℝ, 0 < η →
      ∀ τ : ℕ → D E → Time, (∀ n, naturalStopping id H (τ n)) →
      ∀ u : ℕ → Time, (∀ n, 0 < u n) → Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => (μ n : Measure (D E))
          {w | η ≤ dist (w.1 (τ n w + u n)) (w.1 (τ n w))}) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) :=
  tendsto_of_fdd_of_optional_increment_of_complete μ ν
    (fun _ t => tendsto_jointLaw_of_dense_of_optional_increment μ ν S hS hfdd hstop t) hstop

end LatticeProb.Cadlag.HalfLine
