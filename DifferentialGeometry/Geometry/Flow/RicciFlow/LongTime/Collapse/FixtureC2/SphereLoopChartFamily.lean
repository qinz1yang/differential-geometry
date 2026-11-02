import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopCentres
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopRank
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopSlimCentre
import DifferentialGeometry.Geometry.Collapse.LocalExport.ZeroModelBall
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopFamily
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopFoundations
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FixtureC2.SphereLoopFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FixtureC2.SphereLoopSlimCentre

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop
attribute [local instance] nezero_finrank_euclideanThree_LC87

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Packets

variable (ℓ : LoopLen) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} {D0 : ℝ}
  (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1) (hβ1' : β 1 < 1)
  (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20) (hthin : β 1 / 2 + D0 / R ≤ 1 / 100)
  (hℓ : 8 * R / β 1 ≤ ℓ.1)
  {Δ σs vs : ℝ} {K : ℕ} (hΔ : 1 ≤ Δ) (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs)
  (hK : 5 ≤ K) (hR1 : 1 ≤ R) (hD00 : 0 ≤ D0) (z₀ : S2) {N : ℕ} (hN : ℓ.1 = N * (Δ * R))
  (hΔR : 2 * D0 ≤ Δ * R) (hβ0 : β 1 < slimBeta0 hR z₀ hΔ hσs hσs1 hvs hK)
  {Lam σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ} (hbs : b + s ≤ 1 / 100)

include hR1 hD00 hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hN hΔR hβ0 hσs hσs1 hvs hK hbs in
def loopFamilyE :
    LocalChartFamilyE (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ)
      (fun _ => R) (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ where
  contMDiff_scale := contMDiff_const
  lipschitz_scale := (LipschitzWith.const R).weaken zero_le
  circle := loopCircle ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ
  slim := loopSlim ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hΔ hσs hσs1 hvs hK hR1 hD00 z₀ hN hΔR
    hβ0
  edge := loopEdge ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ hbs
  exhaustion := fun x => by
    obtain ⟨k, hk⟩ := loopCentres_cover ℓ z₀ (loop_sp_pos hR hΔ) hN hD00 hD0 x
    refine Or.inr (Or.inr (Or.inl ⟨loopCentre ℓ z₀ (Δ * R) k, ⟨k, rfl⟩, ?_⟩))
    rw [mem_ball]
    have := loop_sp_pos hR hΔ
    linarith
  circle_cutoff_eq := fun j hj => absurd hj (notMem_empty j)
  slim_cutoff_eq := fun j hj => (Classical.choose_spec (exists_slimCentre_loop hΔ hσs hσs1
    hvs hK hR hR1 z₀ ℓ (loop_two_R_le ℓ hR hβ1 hβ1' hℓ) j (loopSlimA ℓ z₀ j hj)
    (loopSlimHja ℓ z₀ j hj) hβ1 hβ0
    (loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ j))).1
  sectional_buffer := fun _ _ _ _ y _ =>
    (loopMetric3_sectional ℓ y).mono (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _)))
  edge_coarse := fun j hj => absurd hj (notMem_empty j)

include hR1 hD00 hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hN hΔR hβ0 hσs hσs1 hvs hK hbs in
def sphereLoopChartFamilyWithZeroCurvatureAndEdgeSections :
    LocalChartFamilyWithZeroCurvatureAndEdgeSections (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ)
      (fun _ => R) (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
      Λz where
  toLocalChartFamilyE := loopFamilyE ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hΔ hσs hσs1 hvs hK
    hR1 hD00 z₀ hN hΔR hβ0 hbs
  circleAdapted := fun j hj => absurd hj (notMem_empty j)
  N := fun _ => LoopC ℓ
  C := fun _ => PUnit.{1}
  instMetricN := fun _ => loop ℓ
  instChartedN := fun _ => inferInstance
  instMetricC := fun _ => inferInstance
  o := fun _ => PUnit.unit
  zero := loopZero ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ
  edgeDisk := fun j hj => absurd hj (notMem_empty j)
  circle_residual := fun j hj => absurd hj (notMem_empty j)
  zero_local_comparison := fun c hc => absurd hc (notMem_empty c)
  slim_value := fun j hj => (Classical.choose_spec (exists_slimCentre_loop hΔ hσs hσs1
    hvs hK hR hR1 z₀ ℓ (loop_two_R_le ℓ hR hβ1 hβ1' hℓ) j (loopSlimA ℓ z₀ j hj)
    (loopSlimHja ℓ z₀ j hj) hβ1 hβ0
    (loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ j))).2
  zero_shell_split := fun c hc => absurd hc (notMem_empty c)
  zero_adapted := fun c hc => absurd hc (notMem_empty c)
  zero_curvature := fun c hc => absurd hc (notMem_empty c)
  edge_section := fun j hj => absurd hj (notMem_empty j)

include hR1 hD00 hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hN hΔR hβ0 hσs hσs1 hvs hK hbs in
def loopChartFamilyWithWeakEdgeDensity :
    LocalChartFamilyWithWeakEdgeDensity (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ)
      (fun _ => R) (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
      Λz where
  toLocalChartFamilyWithZeroCurvatureAndEdgeSections := sphereLoopChartFamilyWithZeroCurvatureAndEdgeSections ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hΔ hσs hσs1
    hvs hK hR1 hD00 z₀ hN hΔR hβ0 hbs
  weak_edge_density := fun p _ hns =>
    absurd (loopSlimFactor ℓ hR hD0 hβ1 hβ1' hthin hℓ hΔ p) hns

variable (oM : ManifoldOrientation 𝓘(ℝ, E3) (LoopC ℓ) 3)

include hR1 hD00 hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hN hΔR hβ0 hσs hσs1 hvs hK hbs in
def sphereLoopChartFamilyWithZeroSublevelTypes :
    LocalChartFamilyWithZeroSublevelTypes (LoopC ℓ) (loopMetric3 ℓ) (loopMetric3_riemannianEDist_eq_dist ℓ)
      (fun _ => R) (fun _ => hR) Lam β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
      Λz oM where
  toLocalChartFamilyWithWeakEdgeDensity := loopChartFamilyWithWeakEdgeDensity ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hΔ hσs hσs1
    hvs hK hR1 hD00 z₀ hN hΔR hβ0 hbs
  zero_sublevel_types := fun c hc => absurd hc (notMem_empty c)

end Packets

end DifferentialGeometry.Geometry.Collapse
