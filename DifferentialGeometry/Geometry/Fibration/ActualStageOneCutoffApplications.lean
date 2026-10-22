import DifferentialGeometry.Geometry.Fibration.ActualStageOneCutoff
import DifferentialGeometry.Geometry.Fibration.ActualBlockBudgets

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricNSA_GAF
    (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNSA_GAF
    (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCSA_GAF
    (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem gaf02_stageOne_core_plateau
    (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (j : P.circle.finite_centres.toFinset) {p : X} (hp : p ∈ ball j.1 (2 * ρ j.1)) :
    markerLocalitySourceCutoff lc87EdgeTransition (fun i => ρ i.1) (gafCircleVector P)
      (gafCircleMarker P) (cgpGlobalMap P.toLocalChartFamily P.zero p) = 1 := by
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hrj := hρ j.1
  have hp200 : p ∈ ball j.1 (200 * ρ j.1) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 200) (le_of_lt hrj)) hp
  have hj200 : j.1 ∈ ball j.1 (200 * ρ j.1) :=
    mem_ball_self (mul_pos (by norm_num : (0 : ℝ) < 200) hrj)
  have hlip := cgpCircleCoord_lipschitz P.toLocalChartFamily hj p hp200 j.1 hj200
  have hcen : cgpCircleCoord P.toLocalChartFamily j.1 hj j.1 = 0 := by
    have hc := P.circle.chart_center j.1 hj
    let c := P.circle.chart j.1 hj
    let mR : MetricSpace X := mX.rescale (ρ j.1)⁻¹ (inv_pos.mpr (hρ j.1))
    have h0 := c.coord_center
    rw [hc] at h0
    exact h0
  rw [hcen, sub_zero] at hlip
  have hd : dist p j.1 < 2 * ρ j.1 := hp
  have hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6 := by
    change ‖cgpCircleCoord P.toLocalChartFamily j.1 hj p‖ < 6
    have h6 : 2 / ρ j.1 * dist p j.1 < 6 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hrj]
      linarith only [hd, hrj]
    exact lt_of_le_of_lt hlip h6
  exact (gaf02_stageOne_sourceCutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1).2.2.1 p
    ⟨j, hp200, hη⟩

theorem gaf02_stageOne_vanishing
    (P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    {p : X} (hp : ∀ j : P.circle.finite_centres.toFinset, p ∈ ball j.1 (200 * ρ j.1) →
      13 / 2 < ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖) :
    markerLocalitySourceCutoff lc87EdgeTransition (fun i => ρ i.1) (gafCircleVector P)
      (gafCircleMarker P) (cgpGlobalMap P.toLocalChartFamily P.zero p) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  obtain ⟨j, hj, hη⟩ :=
    (gaf02_stageOne_sourceCutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1).2.2.2.1 p hmem
  exact absurd hη (not_le.mpr (hp j hj))

end DifferentialGeometry.Geometry.Collapse
