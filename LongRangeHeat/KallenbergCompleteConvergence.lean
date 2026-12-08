module

public import LongRangeHeat.KallenbergContainmentOptional
public import LongRangeHeat.KallenbergMultiscaleContainment
public import LongRangeHeat.KallenbergMarginalCompact

@[expose] public section

/-!
# Convergence on complete state spaces

Finite-dimensional convergence and vanishing optional increments imply weak convergence
of càdlàg path laws over a complete separable metric space.
-/

namespace LatticeProb.Cadlag.HalfLine

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

/-- Finite-dimensional convergence and vanishing increments at bounded natural
stopping times imply weak convergence on the half-line Skorokhod space. -/
theorem tendsto_of_fdd_of_optional_increment_of_complete
    {E : Type} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure (D E)) (ν : ProbabilityMeasure (D E))
    (hfdd : ∀ (k : ℕ) (ts : Fin k → Time),
      Tendsto (fun n => jointLaw (μ n) ts) atTop (𝓝 (jointLaw ν ts)))
    (hstop : ∀ H : ℝ, 0 < H → ∀ η : ℝ, 0 < η →
      ∀ τ : ℕ → D E → Time, (∀ n, naturalStopping id H (τ n)) →
      ∀ u : ℕ → Time, (∀ n, 0 < u n) → Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => (μ n : Measure (D E))
          {w | η ≤ dist (w.1 (τ n w + u n)) (w.1 (τ n w))}) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) := by
  have hmarg : ∀ (t : Time) (p : ℝ), 0 < p → ∃ K : Set E, IsCompact K ∧ ∀ n,
      (μ n : Measure (D E)) {w | w.1 t ∉ K} ≤ ENNReal.ofReal p := by
    intro t p hp
    apply exists_marginal_compact_of_tendsto μ ν t _ hp
    let ts : Fin 1 → Time := fun _ => t
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => jointLaw (μ n) ts) (jointLaw ν ts) (hfdd 1 ts)
      (continuous_apply (0 : Fin 1))
    have heq (ρ : ProbabilityMeasure (D E)) :
        (jointLaw ρ ts).map (fun x : Fin 1 → E => x 0) =
          ρ.map (fun w : D E => w.1 t) := by
      apply Subtype.ext
      change Measure.map (fun x : Fin 1 → E => x 0)
        (Measure.map (fun w : D E => fun i => w.1 (ts i)) (ρ : Measure (D E))) =
        Measure.map (fun w : D E => w.1 t) (ρ : Measure (D E))
      rw [Measure.map_map (measurable_pi_apply (0 : Fin 1)) (measurable_eval_family ts)]
      rfl
    simpa only [heq] using hmap
  have hpart : ∀ (t : Time), 0 < t → ∀ (η : ℝ), 0 < η → ∀ (p : ℝ), 0 < p →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n,
        (μ n : Measure (D E)) {w | ¬ HasOscillationPartition w t δ η} ≤ ENNReal.ofReal p := by
    intro t ht η hη p hp
    obtain ⟨δ, hδ, hbound⟩ := exists_uniform_partition_of_stopping μ hstop t ht hη
      (ENNReal.ofReal_pos.mpr hp)
    exact ⟨δ, hδ, fun n => (hbound n).le⟩
  have hcontain : ∀ (t : Time) (p : ℝ), 0 < p → ∃ S : Set E, IsCompact S ∧ ∀ n,
      (μ n : Measure (D E)) {w | ∃ s ≤ t, w.1 s ∉ S} ≤ ENNReal.ofReal p := by
    intro t p hp
    apply exists_compact_measure_excursion_le_of_complete
      (fun n => (μ n : Measure (D E))) (fun _ => id) t hmarg ?_ hp
    intro η q hη hq
    exact hpart (t + 1) (by positivity) η hη q hq
  exact tendsto_of_compact_containment_of_optional_increment_of_jointLaw_tendsto_positive
    μ ν hcontain (fun k ts _ => hfdd k ts) hstop

end LatticeProb.Cadlag.HalfLine
