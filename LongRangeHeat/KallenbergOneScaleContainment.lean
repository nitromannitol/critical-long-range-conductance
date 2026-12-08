module

public import LongRangeHeat.KallenbergCompactContainment

@[expose] public section

/-!
# One-scale containment from finite observations

Uniformly tight observations and an oscillation partition bound control excursions
from a fixed compact set at one spatial scale.
-/

namespace LatticeProb.Cadlag.HalfLine

open Set MeasureTheory
open scoped ENNReal

variable {E : Type} [MetricSpace E]

/-- Marginal tightness and a partition estimate control the probability that a path
value through `T` is farther than `η` from every point of a common compact set. -/
theorem exists_compact_measure_far_le
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → D E) (T : Time)
    {δ η p : ℝ} (hδ : 0 < δ) (hp : 0 < p)
    (hmarg : ∀ (u : Time) (q : ℝ), 0 < q → ∃ K : Set E, IsCompact K ∧ ∀ n,
      P n {ω | (Y n ω).1 u ∉ K} ≤ ENNReal.ofReal q)
    (hpart : ∀ n,
      P n {ω | ¬ HasOscillationPartition (Y n ω) (T + 1) δ η} ≤ ENNReal.ofReal (p / 2)) :
    ∃ K : Set E, IsCompact K ∧ ∀ n,
      P n {ω | ∃ s ≤ T, ∀ z ∈ K, η < dist ((Y n ω).1 s) z} ≤ ENNReal.ofReal p := by
  classical
  obtain ⟨G, hG⟩ := exists_finite_observations_of_oscillation_partition (E := E) (η := η) T hδ
  let q : ℝ := p / (2 * ((G.card : ℝ) + 1))
  have hq : 0 < q := by dsimp [q]; positivity
  choose K hKcompact hKbound using fun u => hmarg u q hq
  let S : Set E := ⋃ u ∈ G, K u
  have hS : IsCompact S := G.isCompact_biUnion (fun u _ => hKcompact u)
  refine ⟨S, hS, fun n => ?_⟩
  have hsum : (∑ _u ∈ G, ENNReal.ofReal q) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hq.le)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Finset.sum_const, nsmul_eq_mul]
    dsimp [q]
    have hc : 0 ≤ (G.card : ℝ) := Nat.cast_nonneg _
    have hd : 0 < 2 * ((G.card : ℝ) + 1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith
  have ht : ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  calc
    _ ≤ P n ({ω | ¬ HasOscillationPartition (Y n ω) (T + 1) δ η} ∪
        ⋃ u ∈ G, {ω | (Y n ω).1 u ∉ K u}) := by
      apply measure_mono
      rintro ω ⟨s, hs, hfar⟩
      by_cases hpartω : HasOscillationPartition (Y n ω) (T + 1) δ η
      · right
        obtain ⟨u, hu, hdist⟩ := hG (Y n ω) hpartω s hs
        have hout : (Y n ω).1 u ∉ K u := by
          intro huK
          have huS : (Y n ω).1 u ∈ S := Set.mem_iUnion.mpr
            ⟨u, Set.mem_iUnion.mpr ⟨hu, huK⟩⟩
          exact (not_lt_of_ge hdist) (hfar ((Y n ω).1 u) huS)
        exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu, hout⟩⟩
      · exact Or.inl hpartω
    _ ≤ P n {ω | ¬ HasOscillationPartition (Y n ω) (T + 1) δ η} +
        P n (⋃ u ∈ G, {ω | (Y n ω).1 u ∉ K u}) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (p / 2) + ∑ _u ∈ G, ENNReal.ofReal q := by
      exact add_le_add (hpart n) ((measure_biUnion_finset_le G _).trans
        (Finset.sum_le_sum fun u _ => hKbound u n))
    _ ≤ ENNReal.ofReal p := (add_le_add le_rfl hsum).trans_eq ht

end LatticeProb.Cadlag.HalfLine
