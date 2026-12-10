module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartCutoffProfiles
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyApplications
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimChartValueTolerance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.SlimFibreTypeThresholdApplications
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelEmbedding
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingFactorCompactness
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactor
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimProductModel
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.LConsMergeNoncompact
public import DifferentialGeometry.Geometry.Collapse.SimultaneousAnnularProduction
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Metric.Splitting.CompactCylinder
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelProjectionGeometry

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe uE uH u v

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_slimCentre_with_formula_threshold_vs {Δ σs vs : ℝ} (hΔ1 : 1 ≤ Δ) (hσs : 0 < σs)
    (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs) (K : ℕ) (hK : 5 ≤ K) {v : ℝ} (hv : 0 < v)
    (𝒜 : ℝ → ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β₁ : ℝ, 0 < β₁ → β₁ < β₀ →
      ∀ (X : Type) [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)),
        ManifoldOrientation (𝓡 3) X 3 →
      ∀ (ρ : X → ℝ) (hρpos : ∀ p, 0 < ρ p) (j : X) (a : ℝ), 4 * β₁⁻¹ + 4 < a →
        (∃ (Z : Type) (mZ : MetricSpace Z) (z : Z), letI := mZ
          Bornology.IsBounded (univ : Set Z) ∧ diam (univ : Set Z) < 1000 * Δ ∧
          Nonempty (@KleinerLottApprox X (WithLp 2 (ℝ × Z))
            (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) _ j
            (WithLp.toLp 2 ((0 : ℝ), z)) β₁)) →
        (∀ x ∈ ball j (β₁⁻¹ * ρ j), SectionalBoundedBelowAt g x (-(β₁ / ρ j) ^ 2)) →
        (0 < v ∧ v ≤ (DifferentialGeometry.Geometry.Measure.ballVolume (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) j 1).toReal ∧
          (∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) j (a / 4),
            SectionalBoundedBelowAt (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) y
              (-((a / 4) ^ 2)⁻¹)) ∧
          ∀ R, 0 < R → 2 * R + 2 < a → ∀ k ≤ K,
            ∀ y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) j R,
              curvatureDerivativeNorm (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) k y ≤ 𝒜 R) →
        ∃ S : Collapse.SlimCentre X g hmetric ρ hρpos β₁ Δ σs K j,
          (let P := S.zeroLevelChart
          letI := S.instZ
          let hMc : CompleteSpace X := complete_of_compact
          letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI := Collapse.radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
            Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g).toContinuousRiemannianMetric)
          letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
            Collapse.radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
          letI : CompleteSpace X :=
            (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
          P.cutoff = P.toSlimChart.formulaCutoff) ∧
          ∀ x ∈ ball j (10 ^ 6 * Δ * ρ j), |S.coord x -
            (letI := S.instZ
             @KleinerLottApprox.toFun X (WithLp 2 (ℝ × S.Z))
              (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))) _ j _ β₁ S.split x).fst| < vs := by
  have hΔpos : 0 < Δ := by linarith
  obtain ⟨βs₀, hβs₀, hslimc⟩ :=
    Collapse.exists_slimChart_at_centre_vs.{0, 0, 0, 0} (E := E3) (H := E3) (I := 𝓘(ℝ, E3)) hΔ1 hσs hσs1
      hvs
  obtain ⟨βf, hβf, hfib⟩ := Perelman.Collapse.FiniteSurface.exists_slimChart_connected_zeroLevel_sphere_or_torus_threshold.{0, 0} hΔ1 hσs hσs1 K hK one_pos hv 𝒜
  obtain ⟨βm, hβm, hmod⟩ := Collapse.slimChart_model_embedding_threshold.{0, 0} hΔ1 hσs hσs1 K hK one_pos
    hv 𝒜
  refine ⟨min βs₀ (min βf βm), lt_min hβs₀ (lt_min hβf hβm),
    fun β₁ hβ1 hβ1b X mX _ _ _ g hmetric o ρ hρpos j a hαβ hJ hsecj hdata => ?_⟩
  have hβ1s : β₁ < βs₀ := hβ1b.trans_le (min_le_left _ _)
  have hβf1 : β₁ < βf := hβ1b.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hβm1 : β₁ < βm := hβ1b.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hβinv : 0 < β₁⁻¹ := inv_pos.mpr hβ1
  obtain ⟨Z, mZ, z, hbdd, hdiam, ⟨αs⟩⟩ := hJ
  have hD : ∀ y y' : Z, dist y y' ≤ 10 ^ 3 * Δ := fun y y' =>
    (dist_le_diam_of_mem hbdd (mem_univ y) (mem_univ y')).trans (by linarith)
  obtain ⟨c, hcv⟩ := hslimc β₁ hβ1 hβ1s X g hmetric (ρ j) (hρpos j) j Z z hD αs hsecj
  obtain ⟨-, hvol0, hsec0, hder0⟩ := hdata
  have hconn0 : ConnectedSpace X := connectedSpace_of_aligned_metric g hmetric j
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
  let bR := Collapse.radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    Collapse.radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρpos j))
  let kR : CompleteSpace X :=
    (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρpos j))).mpr hMc
  let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
    scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρpos j)) 2) g
  have hnR : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle gR
  have hconn : ConnectedSpace X := hconn0
  have hmeq : Collapse.normalizedCenterMetric g (ρ j) (hρpos j) = gR := by
    have key : ∀ (c d : ℝ) (hc : 0 < c) (hd : 0 < d), c = d →
        scaleMetric c hc g = scaleMetric d hd g := by
      rintro c d hc hd rfl
      rfl
    exact key _ _ _ _ (inv_pow (ρ j) 2).symm
  have hball : ∀ r, riemannianBallOf gR j r = ball j r := fun r =>
    DifferentialGeometry.Geometry.Metric.riemannianBallOf_eq_ball_of_isMetricNorm gR hnR j r
  have hvol : ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) X gR (ball j 1) := by
    rw [hmeq] at hvol0
    rw [← hball 1]
    exact (ENNReal.ofReal_le_ofReal hvol0).trans ENNReal.ofReal_toReal_le
  have hsec : ∀ y ∈ ball j β₁⁻¹, SectionalBoundedBelowAt gR y (-β₁ ^ 2) := by
    intro y hy
    have hq : β₁⁻¹ ≤ a / 4 := by linarith
    have hy' : y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) j
        (a / 4) := by
      rw [hmeq, hball]
      exact _root_.Metric.ball_subset_ball hq hy
    have hs := hsec0 y hy'
    rw [hmeq] at hs
    refine hs.mono ?_
    rw [neg_le_neg_iff, ← inv_pow]
    have hα4 : 0 < a / 4 := hβinv.trans_le hq
    have hinv : (a / 4)⁻¹ ≤ β₁ := by
      rw [inv_le_comm₀ hα4 hβ1]
      exact hq
    exact pow_le_pow_left₀ (inv_pos.mpr hα4).le hinv 2
  have hcurv : ∀ R, 0 < R → R < β₁⁻¹ → ∀ k ≤ K, ∀ y ∈ ball j R,
      curvDerivNorm k gR y ≤ 𝒜 R := by
    intro R hR hRβ k hk y hy
    have hy' : y ∈ riemannianBallOf (Collapse.normalizedCenterMetric g (ρ j) (hρpos j)) j R := by
      rw [hmeq, hball]
      exact hy
    have hd := hder0 R hR (by linarith) k hk y hy'
    rw [hmeq, curvatureDerivativeNorm_eq_curvDerivNorm] at hd
    exact hd
  let c' := c.withFormulaCutoff hΔpos
  obtain ⟨-, hP⟩ := hfib β₁ hβ1 hβf1 X gR hnR o j hvol hcurv hsec Z z αs hD
  have hM := hmod β₁ hβ1 hβm1 X gR hnR o j hvol hcurv hsec Z z αs hD c'
  obtain ⟨P, hPc⟩ := hP c'
  obtain ⟨Mod⟩ := hM
  have hcut : P.cutoff = P.toSlimChart.formulaCutoff := by
    have h1 : P.cutoff = P.toSlimChart.cutoff := rfl
    rw [h1, hPc]
    rfl
  have hcoord : P.toSlimChart.coord = c.coord := by rw [hPc]; rfl
  refine ⟨@Collapse.SlimCentre.mk X mX _ _ _ g hmetric ρ hρpos β₁ Δ σs K j Z mZ z hD αs
    P (hPc ▸ Mod), hcut, fun x hx => ?_⟩
  have hxR : x ∈ @ball X mR.toPseudoMetricSpace j (10 ^ 6 * Δ) := by
    have hx' : @dist X mX.toDist x j < 10 ^ 6 * Δ * ρ j := hx
    change (ρ j)⁻¹ * @dist X mX.toDist x j < 10 ^ 6 * Δ
    rw [inv_mul_lt_iff₀ (hρpos j)]
    linarith
  change |P.toSlimChart.coord x - (αs.toFun x).fst| < vs
  rw [hcoord]
  exact hcv x hxR

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport
