module

public import LongRangeHeat.KallenbergCriterion
public import LongRangeHeat.KallenbergIdentification
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

/-!
# Dense-time finite-dimensional distributions

Uniform optional-increment control gives deterministic-time coupling estimates.
-/

namespace LatticeProb.Cadlag.HalfLine

open Filter MeasureTheory Set TopologicalSpace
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

section DenseConvergence

variable [SeparableSpace E] [BorelSpace E]

/-- Finite-dimensional convergence on a dense set extends to all times under
uniform optional-increment control. -/
theorem tendsto_jointLaw_of_dense_of_optional_increment
    (μ : ℕ → ProbabilityMeasure (D E)) (ν : ProbabilityMeasure (D E))
    (S : Set Time) (hS : Dense S)
    (hfdd : ∀ (k : ℕ) (ts : Fin k → Time), (∀ i, ts i ∈ S) →
      Tendsto (fun n => jointLaw (μ n) ts) atTop (𝓝 (jointLaw ν ts)))
    (hstop : ∀ H : ℝ, 0 < H → ∀ η : ℝ, 0 < η →
      ∀ τ : ℕ → D E → Time, (∀ n, naturalStopping id H (τ n)) →
      ∀ u : ℕ → Time, (∀ n, 0 < u n) → Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => (μ n : Measure (D E))
          {w | η ≤ dist (w.1 (τ n w + u n)) (w.1 (τ n w))}) atTop (𝓝 0))
    {k : ℕ} (t : Fin k → Time) :
    Tendsto (fun n => jointLaw (μ n) t) atTop (𝓝 (jointLaw ν t)) := by
  classical
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  intro F ⟨M, hM⟩ ⟨L, hL⟩
  let x₀ : D E := ν.nonempty.some
  have hM0 : 0 ≤ M := by simpa using hM (fun i => x₀.1 (t i)) (fun i => x₀.1 (t i))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨a, ha, hLa⟩ := exists_pos_mul_lt (show 0 < ε / 6 by positivity) (L : ℝ)
  obtain ⟨p, hp, hMp⟩ := exists_pos_mul_lt (show 0 < ε / 6 by positivity) (M * (k : ℝ))
  let H : ℝ := 1 + ∑ i, (t i : ℝ)
  have hH : 0 < H := by
    dsimp [H]
    have : 0 ≤ ∑ i, (t i : ℝ) := Finset.sum_nonneg fun i _ => (t i).2
    linarith
  have htH (i : Fin k) : (t i : ℝ) ≤ H := by
    dsimp [H]
    have := Finset.single_le_sum (f := fun i => (t i : ℝ))
      (fun i _ => (t i).2) (Finset.mem_univ i)
    linarith
  obtain ⟨δ, hδ, N, hN⟩ := exists_pos_eventually_uniform_eval_family_increment μ hH ha
    (hstop H hH a ha) (ENNReal.ofReal_pos.mpr hp) k
  have hex (i : Fin k) := hS.exists_seq_strictAnti_tendsto (t i)
  choose u huanti huS hulim using hex
  have hwithin (i : Fin k) :
      Tendsto (fun n => u i n) atTop (𝓝[Set.Ici (t i)] (t i)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hulim i, Eventually.of_forall fun n => ?_⟩
    change t i ≤ u i n
    exact le_of_lt ((huS i n).1)
  have hvec : Tendsto (fun n i => (u i n : ℝ)) atTop (𝓝 (fun i => (t i : ℝ))) :=
    tendsto_pi_nhds.mpr fun i => continuous_subtype_val.tendsto (t i) |>.comp (hulim i)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hvec δ hδ
  have hv := tendsto_jointLaw_of_tendsto_right ν (fun n i => u i n) t hwithin
  have hvF := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hv)
    F ⟨M, hM⟩ ⟨L, hL⟩
  obtain ⟨J', hJ'⟩ := Metric.tendsto_atTop.mp hvF (ε / 3) (by positivity)
  let j := max J J'
  let s : Fin k → Time := fun i => u i j
  have hst (i : Fin k) : t i ≤ s i := le_of_lt (huS i j).1
  have hsd (i : Fin k) : (s i : ℝ) - (t i : ℝ) ≤ δ := by
    have := (dist_pi_lt_iff hδ).mp (hJ j (le_max_left _ _)) i
    simp only [Real.dist_eq] at this
    exact (le_abs_self _).trans (le_of_lt this)
  have hvclose : |(∫ x, F x ∂(jointLaw ν s : Measure (Fin k → E))) -
      (∫ x, F x ∂(jointLaw ν t : Measure (Fin k → E)))| < ε / 3 := by
    simpa only [Real.dist_eq, s, j] using hJ' j (le_max_right _ _)
  have hμF := (tendsto_iff_forall_lipschitz_integral_tendsto.mp
    (hfdd k s (fun i => (huS i j).2))) F ⟨M, hM⟩ ⟨L, hL⟩
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.mp hμF (ε / 3) (by positivity)
  refine ⟨max N N', fun n hn => ?_⟩
  have htail := hN n (le_trans (le_max_left _ _) hn) s t htH hst hsd
  have htail' : (μ n : Measure (D E)).real
      {w | a ≤ dist (fun i => w.1 (s i)) (fun i => w.1 (t i))} ≤ (k : ℝ) * p := by
    calc
      _ ≤ (∑ _i : Fin k, ENNReal.ofReal p).toReal :=
        ENNReal.toReal_mono (by
          apply ENNReal.sum_ne_top.mpr
          intro i hi
          exact ENNReal.ofReal_ne_top) htail
      _ = (k : ℝ) * p := by simp [hp.le]
  have hbound := abs_integral_sub_le_of_lipschitz (μ n)
    (fun w i => w.1 (s i)) (fun w i => w.1 (t i))
    (measurable_eval_family s) (measurable_eval_family t)
    (fun i => x₀.1 (t i)) F L hL M hM ha.le
  have hmap (r : Fin k → Time) :
      (∫ x, F x ∂(jointLaw (μ n) r : Measure (Fin k → E))) =
        ∫ w, F (fun i => w.1 (r i)) ∂(μ n : Measure (D E)) := by
    simp only [jointLaw, ProbabilityMeasure.toMeasure_map]
    exact integral_map (measurable_eval_family r).aemeasurable hL.continuous.aestronglyMeasurable
  rw [← hmap s, ← hmap t] at hbound
  have hbound' : |(∫ x, F x ∂(jointLaw (μ n) s : Measure (Fin k → E))) -
      (∫ x, F x ∂(jointLaw (μ n) t : Measure (Fin k → E)))| < ε / 3 := by
    calc
      _ ≤ (L : ℝ) * a + M * (μ n : Measure (D E)).real
          {w | a ≤ dist (fun i => w.1 (s i)) (fun i => w.1 (t i))} := hbound
      _ ≤ (L : ℝ) * a + M * ((k : ℝ) * p) := by gcongr
      _ < ε / 3 := by nlinarith
  have hmid := hN' n (le_trans (le_max_right _ _) hn)
  simp only [Real.dist_eq] at hmid ⊢
  have htriangle := abs_sub_le
    (∫ x, F x ∂(jointLaw (μ n) t : Measure (Fin k → E)))
    (∫ x, F x ∂(jointLaw (μ n) s : Measure (Fin k → E)))
    (∫ x, F x ∂(jointLaw ν t : Measure (Fin k → E)))
  have htriangle' := abs_sub_le
    (∫ x, F x ∂(jointLaw (μ n) s : Measure (Fin k → E)))
    (∫ x, F x ∂(jointLaw ν s : Measure (Fin k → E)))
    (∫ x, F x ∂(jointLaw ν t : Measure (Fin k → E)))
  rw [abs_sub_comm] at hbound'
  linarith

/-- Dense-time finite-dimensional convergence and optional-increment control
imply weak convergence of path laws in a proper state space. -/
theorem tendsto_of_dense_fdd_of_optional_increment [ProperSpace E]
    (μ : ℕ → ProbabilityMeasure (D E)) (ν : ProbabilityMeasure (D E)) (z : E)
    (S : Set Time) (hS : Dense S)
    (hfdd : ∀ (k : ℕ) (ts : Fin k → Time), (∀ i, ts i ∈ S) →
      Tendsto (fun n => jointLaw (μ n) ts) atTop (𝓝 (jointLaw ν ts)))
    (hstop : ∀ H : ℝ, 0 < H → ∀ η : ℝ, 0 < η →
      ∀ τ : ℕ → D E → Time, (∀ n, naturalStopping id H (τ n)) →
      ∀ u : ℕ → Time, (∀ n, 0 < u n) → Tendsto (fun n => (u n : ℝ)) atTop (𝓝 0) →
        Tendsto (fun n => (μ n : Measure (D E))
          {w | η ≤ dist (w.1 (τ n w + u n)) (w.1 (τ n w))}) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ν) :=
  tendsto_of_fdd_of_optional_increment μ ν z
    (fun _ t => tendsto_jointLaw_of_dense_of_optional_increment μ ν S hS hfdd hstop t) hstop

end DenseConvergence

end LatticeProb.Cadlag.HalfLine
