module

public import LongRange.Walk.InvariancePrinciple

@[expose] public section

/-!
# quenched invariance principle

A statement-preserving wrapper for Theorem 6.2 (`t.qip`).
The cited Gilbarg–Trudinger, Ethier–Kurtz, Murugan–Saloff-Coste and Chen–Kim–Kumagai–Wang
results are explicit hypotheses. The initial position and the Brownian motion are independent.
-/

open Filter MeasureTheory LongRange LatticeProb LatticeProb.Euclidean.Lattice
open LatticeProb.Cadlag.HalfLine
open scoped ENNReal Topology

/-- Theorem 6.2 (`t.qip`): for almost every environment, the rescaled walk started from the
initial density `g` converges in law on the Skorokhod space to `X₀ + sqrt(2 σ̄²) W`, where `X₀` has
density `g`, `W` is a standard Brownian motion independent of `X₀`, and `σ̄² = ā/(2d)`. -/

theorem LongRange.Statements.quenched_invariance_principle
    (h619 : External.GilbargTrudingerBoundaryRegularity)
    (h66 : External.GilbargTrudingerSchauderEstimate)
    (h37 : External.GilbargTrudingerSupEstimate)
    (h637 : External.GilbargTrudingerHolderExtension)
    (h614 : External.GilbargTrudingerExistence)
    (hTK : External.EthierKurtzTrotterKato)
    (hRC : External.EthierKurtzRelativeCompactness)
    (hFdd : External.EthierKurtzConvergenceFromFdd)
    (hMSC : External.MuruganSaloffCoste)
    (hNash : External.ChenKimKumagaiWangNash)
    (hDavies : External.ChenKimKumagaiWangDavies)
    (d : ℕ) (hd : 1 ≤ d) (lam : ℝ)
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (a : Ω → Edge d → ℝ) (hU : AssumptionU P lam a)
    (g : (Fin d → ℝ) → ℝ) (hg : MemLp g 2 volume)
    (hg0 : ∀ᵐ x ∂volume, 0 ≤ g x) (hgc : HasCompactSupport g)
    (hg1 : ∫ x, g x = 1)
    (B : ProbabilityMeasure (BrownianPath d))
    (hB : IsStandardBrownianLaw (B : Measure (BrownianPath d))) :
  let ρ := Measure.map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
    (volume.withDensity (fun x => ENNReal.ofReal (g x)))
  let s := Real.sqrt (2 * (meanConductance P hd a / (2 * (d : ℝ))))
  let F : EuclideanSpace ℝ (Fin d) × BrownianPath d →
      D (EuclideanSpace ℝ (Fin d)) := fun p =>
    D.ofContinuous ⟨(fun t => p.1 + s • p.2 t),
      continuous_const.add (p.2.continuous.const_smul s)⟩
  ∃ ρp : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)), (ρp : Measure _) = ρ ∧
    ∃ _ : Measurable F,
      ∀ᵐ ω ∂P,
        Tendsto
          (fun ε : Eps => pathLaw
            (walkRates hd ε.property.1 hU.lam_pos (a ω) (hU.bounds ω))
            (initialLaw ε.val g ε.property.1 (integrable_initial_density hg hgc) hg0 hg1 :
              Measure (Site d))
            (walkEmbed ε.val))
          epsFilter
          (𝓝 (ProbabilityMeasure.map
            (⟨(ρp : Measure _).prod (B : Measure (BrownianPath d)),
            inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × BrownianPath d))
              F)) :=

by
  exact quenched_invariance_principle_of_cited h619 h66 h37 h637 h614 hTK hRC hFdd hMSC hNash
    hDavies d hd lam P a hU g hg hg0 hgc hg1 B hB
