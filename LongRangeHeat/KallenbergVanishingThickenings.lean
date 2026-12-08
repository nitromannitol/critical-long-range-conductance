module

public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Intersections of vanishing thickenings

Closed thickenings of compact sets with radii tending to zero have compact intersection
in a complete metric space.
-/

open Set Filter
open scoped Topology

/-- The intersection of closed thickenings of compact sets is compact when their radii tend
 to zero. The compact sets need not be nonempty and the radii need not be positive. -/
theorem isCompact_iInter_cthickening_of_tendsto_zero
    {E : Type*} [MetricSpace E] [CompleteSpace E]
    (K : ℕ → Set E) (η : ℕ → ℝ) (hK : ∀ n, IsCompact (K n))
    (hη : Tendsto η atTop (𝓝 0)) :
    IsCompact (⋂ n, Metric.cthickening (η n) (K n)) := by
  have hclosed : IsClosed (⋂ n, Metric.cthickening (η n) (K n)) :=
    isClosed_iInter (fun _ => Metric.isClosed_cthickening)
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨?_, hclosed.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hη).2 (ε / 2) hhalf).exists
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp (hK n).totallyBounded (ε / 2) hhalf
  refine ⟨t, ht, ?_⟩
  intro x hx
  have hxthick : x ∈ Metric.thickening (ε / 2) (K n) :=
    Metric.cthickening_subset_thickening' hhalf hn (K n) (mem_iInter.mp hx n)
  obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hxthick
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (hcover hy)
  apply mem_iUnion₂.mpr
  refine ⟨z, hzt, ?_⟩
  change dist x z < ε
  calc
    dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hxy hyz
    _ = ε := add_halves ε
