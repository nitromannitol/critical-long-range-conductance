module

public import LongRangeHeat.KallenbergDenseFdd
public import LongRangeHeat.KallenbergAnnealedProved
public import LongRange.Support.External.ChenKimKumagaiWangNashProof
public import LongRange.Support.External.ChenKimKumagaiWangDaviesProof

@[expose] public section

/-!
# The Brownian criterion at rational times

Finite-dimensional convergence on rational nonnegative times suffices for the
annealed invariance principle under the optional-increment estimate.
-/

namespace LongRangeHeat

open Filter MeasureTheory Set TopologicalSpace LatticeProb LatticeProb.Cadlag.HalfLine LatticeProb.External
open scoped Topology NNReal
open LongRange (Edge)

/-- The nonnegative real times with rational value form a dense set. -/
theorem dense_rational_times : Dense {t : Time | ∃ q : ℚ, (t : ℝ) = q} := by
  have hsurj : Function.Surjective Real.toNNReal := fun t => ⟨t, Real.toNNReal_coe⟩
  have hd := hsurj.denseRange.comp (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ))
    continuous_real_toNNReal
  apply hd.mono
  rintro t ⟨q, rfl⟩
  by_cases hq : 0 ≤ q
  · exact ⟨q, Real.coe_toNNReal _ (by exact_mod_cast hq)⟩
  · refine ⟨0, ?_⟩
    have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hq)
    simp only [Function.comp_apply, Real.toNNReal_of_nonpos hq', NNReal.coe_zero, Rat.cast_zero]

/-- Ordered rational-time convergence entails convergence for arbitrary finite
rational-time tuples, including repetitions and the empty tuple. -/
theorem tendsto_jointLaw_of_ordered_rational
    {E : Type} [MetricSpace E] [MeasurableSpace E] [SeparableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure (D E)) (ν : ProbabilityMeasure (D E))
    (h : ∀ (k : ℕ), 0 < k → ∀ (ts : Fin k → Time), StrictMono ts →
      (∀ i, ∃ q : ℚ, (ts i : ℝ) = q) →
      Tendsto (fun n => jointLaw (μ n) ts) atTop (𝓝 (jointLaw ν ts)))
    {k : ℕ} (ts : Fin k → Time) (hts : ∀ i, ∃ q : ℚ, (ts i : ℝ) = q) :
    Tendsto (fun n => jointLaw (μ n) ts) atTop (𝓝 (jointLaw ν ts)) := by
  classical
  let s := Finset.univ.image ts
  let e := s.orderIsoOfFin rfl
  let ss : Fin s.card → Time := s.orderEmbOfFin rfl
  let r : Fin k → Fin s.card := fun i => e.symm ⟨ts i, Finset.mem_image.mpr ⟨i,
    Finset.mem_univ i, rfl⟩⟩
  have he : ss ∘ r = ts := by
    funext i
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hrs (i : Fin s.card) : ∃ q : ℚ, (ss i : ℝ) = q := by
    have hi : ss i ∈ s := s.orderEmbOfFin_mem rfl i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    rw [← hj]
    exact hts j
  have hconv : Tendsto (fun n => jointLaw (μ n) ss) atTop (𝓝 (jointLaw ν ss)) := by
    rcases Nat.eq_zero_or_pos s.card with hz | hz
    · have : Subsingleton (ProbabilityMeasure (Fin s.card → E)) := by
        rw [hz]
        exact subsingleton_probabilityMeasure
      exact tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _
    · exact h s.card hz ss (s.orderEmbOfFin rfl).strictMono hrs
  have hc : Continuous (fun x : Fin s.card → E => x ∘ r) :=
    continuous_pi fun i => continuous_apply (r i)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hconv hc
  have heq (ρ : ProbabilityMeasure (D E)) :
      jointLaw ρ (ss ∘ r) = (jointLaw ρ ss).map (fun x : Fin s.card → E => x ∘ r) :=
    jointLaw_reindex ρ ss r
  have hmap' : Tendsto (fun n => jointLaw (μ n) (ss ∘ r)) atTop
      (𝓝 (jointLaw ν (ss ∘ r))) := by
    simp only [heq]
    exact hmap
  simpa only [he] using hmap'

/-- Rational-time finite-dimensional convergence and the annealed increment
estimate imply convergence to scaled Brownian motion. -/
theorem annealed_invariance_of_rational_fdd
    (hNash : ChenKimKumagaiWangNash)
    (hDavies : ChenKimKumagaiWangDavies)
    {d : ℕ} (hd : 1 ≤ d) {lam : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → Edge d → ℝ)
    (hP : ConductanceLaw P lam a)
    (B : ProbabilityMeasure (BrownianPath d))
    (_hB : IsStandardBrownianLaw (B : Measure (BrownianPath d)))
    (hfdd : ∀ (ε : ℕ → ℝ) (hε : ∀ n, ε n ∈ Set.Ioo (0 : ℝ) (1 / 2)),
      Tendsto ε atTop (𝓝 0) → ∀ (k : ℕ), 0 < k → ∀ (ts : Fin k → Time), StrictMono ts →
      (∀ i, ∃ q : ℚ, (ts i : ℝ) = q) →
      Tendsto (fun n => jointLaw (annealedLaw hd P a hP (hε n).1) ts) atTop
        (𝓝 (jointLaw (B.map (scaledBrownianPath ((d : ℝ) ^ (-(1 : ℝ) / 2)))) ts))) :
    Tendsto (fun ε : Set.Ioo (0 : ℝ) (1 / 2) => annealedLaw hd P a hP ε.2.1)
      (Filter.comap Subtype.val (𝓝 0))
      (𝓝 (B.map (scaledBrownianPath ((d : ℝ) ^ (-(1 : ℝ) / 2))))) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro ε hε0
  have hε0' : Tendsto (fun n => ((ε n : Set.Ioo (0 : ℝ) (1 / 2)) : ℝ)) atTop (𝓝 0) :=
    Filter.tendsto_comap_iff.1 hε0
  have hε : ∀ n, ((ε n : Set.Ioo (0 : ℝ) (1 / 2)) : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    fun n => (ε n).2
  apply tendsto_of_dense_fdd_of_optional_increment
    (fun n => annealedLaw hd P a hP (hε n).1) _ 0 _ dense_rational_times
  · intro k ts hts
    exact tendsto_jointLaw_of_ordered_rational _ _
      (hfdd (fun n => (ε n : ℝ)) hε hε0') ts hts
  · intro H hH η hη τ hτ u hupos hu
    exact annealed_tendsto_optional_increment_proved hNash hDavies hd P a hP
      (fun n => (ε n : ℝ)) hε hε0' hH hη τ hτ u hupos hu

/-- Rational-time finite-dimensional convergence implies the annealed invariance
principle, using the Nash inequality and the Davies estimate. -/
theorem annealed_invariance_of_rational_fdd_proved
    {d : ℕ} (hd : 1 ≤ d) {lam : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → Edge d → ℝ)
    (hP : ConductanceLaw P lam a)
    (B : ProbabilityMeasure (BrownianPath d))
    (hB : IsStandardBrownianLaw (B : Measure (BrownianPath d)))
    (hfdd : ∀ (ε : ℕ → ℝ) (hε : ∀ n, ε n ∈ Set.Ioo (0 : ℝ) (1 / 2)),
      Tendsto ε atTop (𝓝 0) → ∀ (k : ℕ), 0 < k → ∀ (ts : Fin k → Time), StrictMono ts →
      (∀ i, ∃ q : ℚ, (ts i : ℝ) = q) →
      Tendsto (fun n => jointLaw (annealedLaw hd P a hP (hε n).1) ts) atTop
        (𝓝 (jointLaw (B.map (scaledBrownianPath ((d : ℝ) ^ (-(1 : ℝ) / 2)))) ts))) :
    Tendsto (fun ε : Set.Ioo (0 : ℝ) (1 / 2) => annealedLaw hd P a hP ε.2.1)
      (Filter.comap Subtype.val (𝓝 0))
      (𝓝 (B.map (scaledBrownianPath ((d : ℝ) ^ (-(1 : ℝ) / 2))))) :=
  annealed_invariance_of_rational_fdd chenKimKumagaiWangNash_holds
    chenKimKumagaiWangDavies_holds hd P a hP B hB hfdd

end LongRangeHeat
