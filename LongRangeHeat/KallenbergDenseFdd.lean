import LongRangeHeat.KallenbergOptional

/-!
# Dense-time finite-dimensional distributions

Uniform optional-increment control gives deterministic-time coupling estimates.
-/

namespace LatticeProb.Cadlag.HalfLine

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {E : Type} [MetricSpace E] [MeasurableSpace E]

/-- Every bounded deterministic time is a natural stopping time. -/
theorem naturalStopping_const_of_le (t : Time) {H : ℝ} (ht : (t : ℝ) ≤ H) :
    naturalStopping (id : D E → D E) H (fun _ => t) := by
  refine ⟨fun _ => ht, fun s => ?_⟩
  by_cases h : t ≤ s
  · simp only [h, Set.setOf_true, MeasurableSet.univ]
  · simp only [h, Set.setOf_false, MeasurableSet.empty]

/-- Optional increments control all sufficiently small deterministic right increments
uniformly over late indices and bounded starting times. -/
theorem exists_pos_eventually_uniform_deterministic_increment
    (μ : ℕ → ProbabilityMeasure (D E)) {H η : ℝ} (hH : 0 < H) (hη : 0 < η)
    (hstop : ∀ τ : ℕ → D E → Time, (∀ n, naturalStopping id H (τ n)) →
      ∀ u : ℕ → Time, (∀ n, 0 < u n) → Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => (μ n : Measure (D E))
          {w | η ≤ dist (w.1 (τ n w + u n)) (w.1 (τ n w))}) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ s t : Time,
      (t : ℝ) ≤ H → t ≤ s → (s : ℝ) - (t : ℝ) ≤ δ →
      (μ n : Measure (D E)) {w | η ≤ dist (w.1 s) (w.1 t)} < ε := by
  obtain ⟨δ, hδ, N, hN⟩ :=
    exists_pos_eventually_uniform_optional_increment_of_positive μ (fun _ => id)
      hH hη hstop hε
  refine ⟨δ, hδ, N, fun n hn s t ht hts hst => ?_⟩
  have hs : t + (s - t) = s := add_tsub_cancel_of_le hts
  have hdiff : ((s - t : Time) : ℝ) ≤ δ := by
    simpa only [NNReal.coe_sub hts] using hst
  simpa only [id_eq, hs] using
    hN n hn (fun _ => t) (naturalStopping_const_of_le t ht) (s - t) hdiff

/-- The exceptional event for two finite evaluation vectors is bounded by the
sum of their coordinate exceptional events. -/
theorem measure_eval_family_dist_le_sum (μ : ProbabilityMeasure (D E))
    {k : ℕ} (s t : Fin k → Time) {η : ℝ} (hη : 0 < η) :
    (μ : Measure (D E)) {w | η ≤ dist (fun i => w.1 (s i)) (fun i => w.1 (t i))} ≤
      ∑ i, (μ : Measure (D E)) {w | η ≤ dist (w.1 (s i)) (w.1 (t i))} := by
  calc
    _ ≤ (μ : Measure (D E)) (⋃ i, {w | η ≤ dist (w.1 (s i)) (w.1 (t i))}) := by
      apply measure_mono
      intro w hw
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at *
      by_contra hn
      push_neg at hn
      have hlt : dist (fun i => w.1 (s i)) (fun i => w.1 (t i)) < η :=
        (dist_pi_lt_iff hη).2 hn
      exact (not_le_of_gt hlt) hw
    _ ≤ _ := measure_iUnion_fintype_le _ _

/-- Uniform deterministic increment control extends to finite evaluation vectors. -/
theorem exists_pos_eventually_uniform_eval_family_increment
    (μ : ℕ → ProbabilityMeasure (D E)) {H η : ℝ} (hH : 0 < H) (hη : 0 < η)
    (hstop : ∀ τ : ℕ → D E → Time, (∀ n, naturalStopping id H (τ n)) →
      ∀ u : ℕ → Time, (∀ n, 0 < u n) → Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => (μ n : Measure (D E))
          {w | η ≤ dist (w.1 (τ n w + u n)) (w.1 (τ n w))}) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → ∀ s t : Fin k → Time,
      (∀ i, (t i : ℝ) ≤ H) → (∀ i, t i ≤ s i) →
      (∀ i, (s i : ℝ) - (t i : ℝ) ≤ δ) →
      (μ n : Measure (D E)) {w | η ≤ dist (fun i => w.1 (s i)) (fun i => w.1 (t i))} ≤
        ∑ _i : Fin k, ε := by
  obtain ⟨δ, hδ, N, hN⟩ :=
    exists_pos_eventually_uniform_deterministic_increment μ hH hη hstop hε
  refine ⟨δ, hδ, N, fun n hn s t ht hts hst => ?_⟩
  exact (measure_eval_family_dist_le_sum (μ n) s t hη).trans
    (Finset.sum_le_sum fun i _ => (hN n hn (s i) (t i) (ht i) (hts i) (hst i)).le)

end LatticeProb.Cadlag.HalfLine
