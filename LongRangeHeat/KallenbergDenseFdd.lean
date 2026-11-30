import LongRangeHeat.KallenbergOptional
import LongRangeHeat.KallenbergIdentification
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Dense-time finite-dimensional distributions

Uniform optional-increment control gives deterministic-time coupling estimates.
-/

namespace LatticeProb.Cadlag.HalfLine

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {E : Type} [MetricSpace E] [MeasurableSpace E]

/-- Every bounded deterministic time is a natural stopping time. -/
theorem naturalStopping_const_of_le (t : Time) {H : ℝ} (ht : (t : ℝ) ≤ H) :
    naturalStopping (id : D E → D E) H (fun _ => t) := by
  refine ⟨fun _ => ht, fun s => ?_⟩
  by_cases h : t ≤ s
  · simp only [h, Set.ofPred_true, MeasurableSet.univ]
  · simp only [h, Set.ofPred_false, MeasurableSet.empty]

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

omit [MeasurableSpace E] in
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
      push Not at hn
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

section IntegralEstimate

variable {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]

private theorem abs_integral_sub_le_of_lipschitz
    (P : ProbabilityMeasure Ω) (f g : Ω → X) (hf : Measurable f) (hg : Measurable g)
    (x₀ : X) (F : X → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F)
    (M : ℝ) (hM : ∀ x y, dist (F x) (F y) ≤ M) {a : ℝ} (ha : 0 ≤ a) :
    |(∫ w, F (f w) ∂(P : Measure Ω)) - (∫ w, F (g w) ∂(P : Measure Ω))| ≤
      (L : ℝ) * a + M * (P : Measure Ω).real {w | a ≤ dist (f w) (g w)} := by
  have hcont : Continuous F := hF.continuous
  have h_int_f : Integrable (fun w => F (f w)) (P : Measure Ω) := by
    refine Integrable.of_bound (hcont.measurable.comp hf).aestronglyMeasurable
      (‖F x₀‖ + M) (ae_of_all _ fun w => ?_)
    have hb := hM (f w) x₀
    rw [Real.dist_eq] at hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub _ _).trans hb
  have h_int_g : Integrable (fun w => F (g w)) (P : Measure Ω) := by
    refine Integrable.of_bound (hcont.measurable.comp hg).aestronglyMeasurable
      (‖F x₀‖ + M) (ae_of_all _ fun w => ?_)
    have hb := hM (g w) x₀
    rw [Real.dist_eq] at hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub _ _).trans hb
  have h_int : Integrable (fun w => ‖F (f w) - F (g w)‖) (P : Measure Ω) :=
    (h_int_f.sub h_int_g).norm
  have hmeas : MeasurableSet {w | dist (f w) (g w) < a} :=
    measurableSet_lt (hf.dist hg) measurable_const
  rw [← integral_sub h_int_f h_int_g, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ w, ‖F (f w) - F (g w)‖ ∂(P : Measure Ω) := norm_integral_le_integral_norm _
    _ = (∫ w in {w | dist (f w) (g w) < a}, ‖F (f w) - F (g w)‖ ∂(P : Measure Ω)) +
        (∫ w in {w | a ≤ dist (f w) (g w)}, ‖F (f w) - F (g w)‖ ∂(P : Measure Ω)) := by
      symm
      simpa only [Set.compl_ofPred, not_lt] using integral_add_compl hmeas h_int
    _ ≤ (∫ _ in {w | dist (f w) (g w) < a}, (L : ℝ) * a ∂(P : Measure Ω)) +
        (∫ _ in {w | a ≤ dist (f w) (g w)}, M ∂(P : Measure Ω)) := by
      apply add_le_add
      · refine setIntegral_mono_on h_int.integrableOn integrableOn_const hmeas ?_
        intro w hw
        simpa only [dist_eq_norm] using hF.dist_le_mul_of_le (le_of_lt hw)
      · refine setIntegral_mono h_int.integrableOn integrableOn_const fun w => ?_
        simpa only [← dist_eq_norm] using hM (f w) (g w)
    _ = (L : ℝ) * a * (P : Measure Ω).real {w | dist (f w) (g w) < a} +
        M * (P : Measure Ω).real {w | a ≤ dist (f w) (g w)} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        Set.univ_inter, smul_eq_mul]
      ring
    _ ≤ (L : ℝ) * a + M * (P : Measure Ω).real {w | a ≤ dist (f w) (g w)} := by
      apply add_le_add ?_ le_rfl
      calc
        (L : ℝ) * a * (P : Measure Ω).real {w | dist (f w) (g w) < a} ≤
            (L : ℝ) * a * 1 := by
          gcongr
          exact measureReal_le_one
        _ = (L : ℝ) * a := mul_one _

end IntegralEstimate

end LatticeProb.Cadlag.HalfLine
