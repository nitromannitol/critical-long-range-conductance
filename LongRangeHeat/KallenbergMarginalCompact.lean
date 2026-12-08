module

public import LongRangeHeat.KallenbergCriterion

@[expose] public section

/-!
# Compact tightness of convergent marginal laws

Convergence at a fixed time gives a compact set carrying uniformly high marginal mass.
-/

namespace LatticeProb.Cadlag.HalfLine

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

variable {E : Type*} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convergent laws at one time have uniformly tight marginals. -/
theorem exists_marginal_compact_of_tendsto
    (μ : ℕ → ProbabilityMeasure (D E)) (ν : ProbabilityMeasure (D E)) (t : Time)
    (h : Tendsto (fun n => (μ n).map (fun w : D E => w.1 t)) atTop
      (𝓝 (ν.map (fun w : D E => w.1 t))))
    {p : ℝ} (hp : 0 < p) :
    ∃ K : Set E, IsCompact K ∧ ∀ n,
      (μ n : Measure (D E)) {w | w.1 t ∉ K} ≤ ENNReal.ofReal p := by
  let m : ℕ → ProbabilityMeasure E := fun n => (μ n).map (fun w : D E => w.1 t)
  have hc : IsCompact (closure (range m)) := by
    have hcompact := h.isCompact_insert_range
    exact hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hcompact.isClosed)
  have htight := isTightMeasureSet_of_isCompact_closure hc
  obtain ⟨K, hK, hKbound⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp)
  refine ⟨K, hK, fun n => ?_⟩
  have hμ := hKbound (m n : Measure E) ⟨m n, ⟨n, rfl⟩, rfl⟩
  have hmap : (m n : Measure E) Kᶜ = (μ n : Measure (D E))
      ((fun w : D E => w.1 t) ⁻¹' Kᶜ) := by
    exact Measure.map_apply (measurable_eval t) hK.isClosed.measurableSet.compl
  rw [hmap] at hμ
  exact hμ

end LatticeProb.Cadlag.HalfLine
