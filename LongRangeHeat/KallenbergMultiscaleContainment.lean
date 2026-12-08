module

public import LongRangeHeat.KallenbergOneScaleContainment
public import LongRangeHeat.KallenbergVanishingThickenings

@[expose] public section

/-!
# Multiscale compact containment

Uniform marginal tightness and oscillation partition estimates imply compact containment
on every finite time horizon in a complete metric space.
-/

namespace LatticeProb.Cadlag.HalfLine

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- Uniform tightness of the marginals and partition estimates at every positive scale
imply uniform compact containment through a fixed horizon. -/
theorem exists_compact_measure_excursion_le_of_complete
    {E : Type} [MetricSpace E] [CompleteSpace E]
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → D E) (T : Time)
    (hmarg : ∀ (u : Time) (q : ℝ), 0 < q → ∃ K : Set E, IsCompact K ∧ ∀ n,
      P n {ω | (Y n ω).1 u ∉ K} ≤ ENNReal.ofReal q)
    (hpart : ∀ (η q : ℝ), 0 < η → 0 < q → ∃ δ : ℝ, 0 < δ ∧ ∀ n,
      P n {ω | ¬ HasOscillationPartition (Y n ω) (T + 1) δ η} ≤ ENNReal.ofReal q)
    {p : ℝ} (hp : 0 < p) :
    ∃ S : Set E, IsCompact S ∧ ∀ n,
      P n {ω | ∃ s ≤ T, (Y n ω).1 s ∉ S} ≤ ENNReal.ofReal p := by
  classical
  let η : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
  let b : ℕ → ℝ := fun k => (p / 2) * (1 / 2 : ℝ) ^ k
  have hηpos : ∀ k, 0 < η k := fun k => by dsimp [η]; positivity
  have hbpos : ∀ k, 0 < b k := fun k => by dsimp [b]; positivity
  have hηlim : Tendsto η atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hscale : ∀ k, ∃ K : Set E, IsCompact K ∧ ∀ n,
      P n {ω | ∃ s ≤ T, ∀ z ∈ K, η k < dist ((Y n ω).1 s) z} ≤
        ENNReal.ofReal (b k) := by
    intro k
    obtain ⟨δ, hδ, hδbound⟩ := hpart (η k) (b k / 2) (hηpos k) (by positivity)
    exact exists_compact_measure_far_le P Y T hδ (hbpos k) hmarg hδbound
  choose K hK hbound using hscale
  let S : Set E := ⋂ k, Metric.cthickening (η k) (K k)
  refine ⟨S, isCompact_iInter_cthickening_of_tendsto_zero K η hK hηlim, fun n => ?_⟩
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ))]
    norm_num
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  have hbudget : (∑' k, ENNReal.ofReal (b k)) = ENNReal.ofReal p := by
    calc
      _ = ∑' k, ENNReal.ofReal (p / 2) * (2 : ℝ≥0∞)⁻¹ ^ k := by
        apply tsum_congr
        intro k
        rw [show b k = (p / 2) * (1 / 2 : ℝ) ^ k from rfl,
          ENNReal.ofReal_mul (le_of_lt (half_pos hp)),
          ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 / 2 : ℝ)), hhalf]
      _ = ENNReal.ofReal p := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, htwo,
          ← ENNReal.ofReal_mul (le_of_lt (half_pos hp))]
        congr 1
        ring
  calc
    _ ≤ P n (⋃ k, {ω | ∃ s ≤ T, ∀ z ∈ K k, η k < dist ((Y n ω).1 s) z}) := by
      apply measure_mono
      rintro ω ⟨s, hs, hout⟩
      have hex : ∃ k, (Y n ω).1 s ∉ Metric.cthickening (η k) (K k) := by
        simpa only [S, mem_iInter, not_forall] using hout
      obtain ⟨k, hk⟩ := hex
      refine mem_iUnion.mpr ⟨k, s, hs, ?_⟩
      intro z hz
      apply lt_of_not_ge
      intro hd
      exact hk (Metric.mem_cthickening_of_dist_le _ _ _ _ hz hd)
    _ ≤ ∑' k, P n {ω | ∃ s ≤ T, ∀ z ∈ K k, η k < dist ((Y n ω).1 s) z} :=
      measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (b k) := ENNReal.tsum_le_tsum (fun k => hbound k n)
    _ = ENNReal.ofReal p := hbudget

end LatticeProb.Cadlag.HalfLine
