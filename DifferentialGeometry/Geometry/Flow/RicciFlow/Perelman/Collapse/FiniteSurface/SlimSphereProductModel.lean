module

public import DifferentialGeometry.Geometry.Collapse.Inhabitants.SlimSphereProductModel
import all DifferentialGeometry.Geometry.Collapse.Inhabitants.SlimSphereProductModel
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
public import DifferentialGeometry.Geometry.Metric.Splitting.CompactCylinder
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelProjectionGeometry
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.SlimSphere
public import DifferentialGeometry.Geometry.Collapse.Inhabitants.SphereRechart
import all DifferentialGeometry.Geometry.Collapse.Inhabitants.SlimSphere
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pullback

@[expose] public section

noncomputable section
open Bundle Manifold Set Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open scoped Manifold ContDiff
open scoped EuclideanSpace
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] sphereCompact
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

local notation "C" => sphereCylinderRechart

local instance threeMetricApp : MetricSpace C := slimSphereThreeMetricSpace
local instance threeUniformApp : UniformSpace C := threeMetricApp.toUniformSpace
local instance threeEMetricApp : PseudoEMetricSpace C := threeMetricApp.toPseudoEMetricSpace
local instance threePseudoMetricApp : PseudoMetricSpace C := threeMetricApp.toPseudoMetricSpace
local instance threeBundleApp : RiemannianBundle (fun x : C => TangentSpace (𝓡 3) x) :=
  slimSphereThreeRiemannianBundle

local instance threeRiemannianApp : IsRiemannianManifold (𝓡 3) C :=
  inducedMetricSpace_isRiemannianManifold slimSphereThreeMetric
local instance threeContinuousApp : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
    (fun x : C => TangentSpace (𝓡 3) x) :=
  Bundle.instIsContinuousRiemannianBundle (slimSphereThreeMetric.toContinuousRiemannianMetric)
attribute [local instance] DifferentialGeometry.Geometry.Collapse.instSigmaCompactSpaceSphereCylinderRechart
local instance threeCompleteApp : CompleteSpace C :=
  (RiemannianMetricComplete.pullbackCross slimSphereMetric
    sphereCylinderRechartDiffeomorph.symm
    ((RiemannianMetricComplete.of_compact
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
        (euclideanMetric_complete (E := ℝ)))).complete

attribute [local instance] DifferentialGeometry.Geometry.Collapse.threeC1

theorem exists_slimSphere_productModel :
    ∃ Δ β : ℝ, 1 ≤ Δ ∧ 0 < β ∧ β < 1 ∧
      ∃ (Y : Type) (mY : MetricSpace Y), letI := mY
      ∃ (y : Y) (p : C) (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y)) β),
        (∀ a b : Y, dist a b ≤ 10 ^ 3 * Δ) ∧
        ∃ P : SlimZeroLevelChart slimSphereThreeMetric slimSphereThreeMetricNorm Δ (1 / 100) α,
          Nonempty (SlimProductModel P.toSlimChart 5) := by
  obtain ⟨Δ, hΔ, Y, mY, y, e, he, hdiam⟩ := exists_slimSphereThree_splitting
  let factorMetric : MetricSpace Y := mY
  let p := sphereCylinderRechartDiffeomorph (slimSphereLine 0)
  obtain ⟨o⟩ := exists_slimSphereThree_orientation
  obtain ⟨A, hA⟩ := exists_slimSphereThree_curvature_bounds 5
  let μ := Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) C slimSphereThreeMetric
  let volumePositive : MeasureTheory.Measure.IsOpenPosMeasure μ :=
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isOpenPosMeasure slimSphereThreeMetric
  have hvol0 : 0 < μ (ball p 1) := isOpen_ball.measure_pos μ ⟨p, mem_ball_self zero_lt_one⟩
  obtain ⟨v, hv, hvμ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hvol0
  have hvreal : 0 < (v : ℝ) := by exact_mod_cast hv
  have hvol : ENNReal.ofReal (v : ℝ) ≤ μ (ball p 1) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hvμ.le
  obtain ⟨β₁, hβ₁, hpacket⟩ := exists_slimChart_connected_zeroLevel_sphere_or_torus_threshold hΔ
    (by norm_num : 0 < (1 / 100 : ℝ)) le_rfl 5 (by decide) zero_lt_one hvreal (Function.const ℝ A)
  obtain ⟨β₂, hβ₂, hmodel⟩ := slimChart_model_embedding_threshold hΔ
    (by norm_num : 0 < (1 / 100 : ℝ)) le_rfl 5 (by decide) zero_lt_one hvreal (Function.const ℝ A)
  let β := min (min β₁ β₂) 1 / 2
  have hbmin : 0 < min (min β₁ β₂) 1 := lt_min (lt_min hβ₁ hβ₂) zero_lt_one
  have hβ : 0 < β := half_pos hbmin
  have hβ₁lt : β < β₁ :=
    (half_lt_self hbmin).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hβ₂lt : β < β₂ :=
    (half_lt_self hbmin).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hβone : β < 1 := (half_lt_self hbmin).trans_le (min_le_right _ _)
  let α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y)) β :=
    { error_pos := hβ
      error_lt_one := hβone
      toFun := e
      basepoint := he
      distortion := fun a ha b hb => by
        rw [e.dist_eq, sub_self, abs_zero]
        exact hβ.le
      coverage := fun a ha => by
        have hr : e.symm a ∈ ball p β⁻¹ := by
          rw [mem_ball, ← e.dist_eq, e.apply_symm_apply, he]
          linarith only [ha, hβ]
        have hm : a ∈ e '' ball p β⁻¹ :=
          ⟨e.symm a, hr, e.apply_symm_apply a⟩
        exact (Metric.infDist_le_dist_of_mem hm).trans (by simpa only [dist_self] using hβ.le) }
  have hcurv : ∀ R, 0 < R → R < β⁻¹ → ∀ k ≤ 5, ∀ x ∈ ball p R,
      Curvature.CurvatureOperator.Derivatives.curvDerivNorm k slimSphereThreeMetric x ≤ A :=
    fun R hR hRβ k hk x hx => hA k hk x
  have hsec : ∀ x ∈ ball p β⁻¹, SectionalBoundedBelowAt slimSphereThreeMetric x (-β ^ 2) := by
    intro x hx v w
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg β))
      (Curvature.Riemann.sectionalCurvatureDenominator_nonneg slimSphereThreeMetric x v w)).trans
        (by simpa only [zero_mul] using slimSphereThree_sectional_nonneg x v w)
  obtain ⟨⟨P⟩, hevery⟩ := hpacket β hβ hβ₁lt C slimSphereThreeMetric
    slimSphereThreeMetricNorm o p hvol hcurv hsec Y y α hdiam
  have hm := hmodel β hβ hβ₂lt C slimSphereThreeMetric slimSphereThreeMetricNorm
    o p hvol hcurv hsec Y y α hdiam P.toSlimChart
  exact ⟨Δ, β, hΔ, hβ, hβone, Y, mY, y, p, α, hdiam, P, hm⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface
