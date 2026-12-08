module

public import LongRangeHeat.KallenbergBoundedCollection
public import LongRangeHeat.KallenbergCompleteness
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

/-!
# Tightness from compact containment

Compact containment and oscillation partitions imply tightness of half-line
càdlàg path laws over a complete separable metric state space.
-/

namespace LatticeProb.Cadlag.HalfLine

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- Finite-horizon compact containment and uniform oscillation-partition bounds
imply tightness of a family of path laws. -/
theorem isTightMeasureSet_of_compact_containment_of_oscillation_partition
    {E : Type} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace (D E)]
    (μ : ℕ → ProbabilityMeasure (D E))
    (hcontain : ∀ (t : Time) (p : ℝ), 0 < p → ∃ S : Set E, IsCompact S ∧ ∀ n,
      (μ n : Measure (D E)) {w | ∃ s ≤ t, w.1 s ∉ S} ≤ ENNReal.ofReal p)
    (hpart : ∀ (t : Time), 0 < t → ∀ (η : ℝ), 0 < η → ∀ (p : ℝ), 0 < p →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n,
        (μ n : Measure (D E)) {w | ¬ HasOscillationPartition w t δ η} ≤ ENNReal.ofReal p) :
    IsTightMeasureSet {((μ n : ProbabilityMeasure (D E)) : Measure (D E)) | n} := by
  let : CompleteSpace (D E) := completeSpace_of_complete_state
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
    by_cases htop : ε = ∞
    · exact ⟨1, by norm_num, htop ▸ le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos (ne_of_gt hε) htop,
        le_of_eq (ENNReal.ofReal_toReal htop)⟩
  let t : ℕ → Time := fun k => (k : Time) + 1
  let η : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let p : ℕ → ℝ := fun k => (r / 2) / 2 / 2 ^ k
  have ht0 : ∀ k, 0 < t k := by intro k; simp [t]
  have ht : Tendsto t atTop atTop := by
    exact tendsto_atTop_mono (fun k => by simp [t]) tendsto_natCast_atTop_atTop
  have hη : ∀ k, 0 < η k := by intro k; dsimp [η]; positivity
  have hη0 : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ k, 0 < p k := by intro k; dsimp [p]; positivity
  choose δ hδ hδbound using fun k => hpart (t k) (ht0 k) (η k) (hη k) (p k) (hp k)
  choose S hS hSbound using fun k => hcontain (t k) (p k) (hp k)
  obtain ⟨A, hA, hbound⟩ := exists_totallyBounded_measure_compl_le t δ η ht hδ hη hη0
    S hS (fun n => (μ n : Measure (D E))) (fun _ => id)
    (fun k => ENNReal.ofReal (p k)) (fun k => ENNReal.ofReal (p k))
    (fun n k => hδbound k n) (fun n k => hSbound k n)
  have hsum : (∑' k, ENNReal.ofReal (p k)) = ENNReal.ofReal (r / 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hp k).le)]
    · simp only [p, tsum_geometric_two']
    · exact summable_geometric_two' (r / 2)
  have hbudget : (∑' k, ENNReal.ofReal (p k)) + (∑' k, ENNReal.ofReal (p k)) ≤ ε := by
    rw [hsum, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have : r / 2 + r / 2 = r := by ring
    rw [this]
    exact hrε
  refine ⟨closure A, hA.closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  rintro ρ ⟨n, rfl⟩
  exact ((measure_mono (compl_subset_compl.mpr subset_closure)).trans (hbound n)).trans hbudget

end LatticeProb.Cadlag.HalfLine
