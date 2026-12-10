module

public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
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
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff
open scoped EuclideanSpace
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
attribute [local instance] sphereCompact
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete

namespace DifferentialGeometry.Geometry.Collapse

local notation "C" => sphereCylinderRechart

def slimSphereThreeMetric : SmoothRiemannianMetric (𝓡 3) C :=
  DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross slimSphereMetric sphereCylinderRechartDiffeomorph.symm

abbrev slimSphereThreeMetricSpace : MetricSpace C := inducedMetricSpace slimSphereThreeMetric
local instance threeMetric : MetricSpace C := slimSphereThreeMetricSpace
local instance threeUniform : UniformSpace C := threeMetric.toUniformSpace
local instance threeEMetric : PseudoEMetricSpace C := threeMetric.toPseudoEMetricSpace
local instance threePseudoMetric : PseudoMetricSpace C := threeMetric.toPseudoMetricSpace
abbrev slimSphereThreeRiemannianBundle : RiemannianBundle (fun x : C => TangentSpace (𝓡 3) x) :=
  ⟨slimSphereThreeMetric.toRiemannianMetric⟩
local instance threeBundle : RiemannianBundle (fun x : C => TangentSpace (𝓡 3) x) :=
  slimSphereThreeRiemannianBundle

theorem slimSphereThreeMetricNorm : IsMetricNorm slimSphereThreeMetric :=
  isMetricNorm_of_smoothRiemannianMetric slimSphereThreeMetric

local instance threeRiemannian : IsRiemannianManifold (𝓡 3) C :=
  inducedMetricSpace_isRiemannianManifold slimSphereThreeMetric
local instance threeContinuous : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
    (fun x : C => TangentSpace (𝓡 3) x) :=
  Bundle.instIsContinuousRiemannianBundle (slimSphereThreeMetric.toContinuousRiemannianMetric)
local instance : SigmaCompactSpace C :=
  sphereCylinderRechartDiffeomorph.symm.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
local instance threeComplete : CompleteSpace C :=
  (RiemannianMetricComplete.pullbackCross slimSphereMetric
    sphereCylinderRechartDiffeomorph.symm
    ((RiemannianMetricComplete.of_compact
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
        (euclideanMetric_complete (E := ℝ)))).complete

local notation "M" => sphereCylinder
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

local instance threeC1 : IsManifold (𝓡 3) 1 C :=
  IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold IC 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

def slimSphereThreeIsometry : C ≃ᵢ M where
  toEquiv := sphereCylinderRechartDiffeomorph.symm.toEquiv
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro a b
    change (riemannianEDistOf slimSphereMetric
      (sphereCylinderRechartDiffeomorph.symm a)
      (sphereCylinderRechartDiffeomorph.symm b)).toReal =
        (riemannianEDistOf slimSphereThreeMetric a b).toReal
    exact congrArg ENNReal.toReal
      (riemannianEDistOf_pullbackMetricCross slimSphereMetric
        sphereCylinderRechartDiffeomorph.symm a b).symm

theorem slimSphereThree_sectional_nonneg (x : C) :
    Comparison.SectionalBoundedBelowAt slimSphereThreeMetric x 0 := by
  intro v w
  rw [zero_mul]
  rw [slimSphereThreeMetric, Curvature.metricRm04Standard_pullbackCross]
  simpa only [zero_mul] using slimSphereMetric_sectional_nonneg
    (sphereCylinderRechartDiffeomorph.symm x)
    (mfderiv (𝓡 3) IC sphereCylinderRechartDiffeomorph.symm x v)
    (mfderiv (𝓡 3) IC sphereCylinderRechartDiffeomorph.symm x w)

theorem exists_slimSphereThree_curvature_bounds (K : ℕ) :
    ∃ A : ℝ, ∀ k ≤ K, ∀ x : C,
      Curvature.CurvatureOperator.Derivatives.curvDerivNorm k slimSphereThreeMetric x ≤ A := by
  obtain ⟨A, hA⟩ := exists_slimSphere_curvature_bounds K
  refine ⟨A, fun k hk x => ?_⟩
  exact (DifferentialGeometry.Geometry.Curvature.curvatureDerivativeNorm_pullbackMetricCross
    slimSphereMetric sphereCylinderRechartDiffeomorph.symm k x).trans_le
      (hA k hk (sphereCylinderRechartDiffeomorph.symm x))

private theorem exists_slimSphereThree_orientation :
    Nonempty (ManifoldOrientation (𝓡 3) C 3) := by
  let realSmooth := Topology.Manifold.euclideanSmoothOrientation ℝ
    (Module.finBasis ℝ ℝ).orientation
  obtain ⟨realOrientation, hreal⟩ :=
    Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation 𝓘(ℝ, ℝ) realSmooth
  have realOne : ManifoldOrientation 𝓘(ℝ, ℝ) ℝ 1 := by simpa using realOrientation
  let product := productOrientation (𝓡 2) 𝓘(ℝ, ℝ) (by decide) (by decide)
    (sphereOrientation 2 (by decide)) realOne
  let sourceSmooth := Topology.Manifold.smoothOrientationOfManifoldOrientation IC
    (by simpa using product)
  let targetSmooth := Topology.Manifold.pullbackSmoothOrientation (𝓡 3) IC
    sphereCylinderRechartDiffeomorph.symm sphereCylinderRechartDiffeomorph.symm.contMDiff
    (fun x => (sphereCylinderRechartDiffeomorph.symm.mfderivToContinuousLinearEquiv
      (by simp) x).bijective) sourceSmooth
  obtain ⟨O, hO⟩ :=
    Topology.Manifold.exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 3) targetSmooth
  exact ⟨by simpa using O⟩

theorem exists_slimSphereThree_splitting :
    ∃ Δ : ℝ, 1 ≤ Δ ∧
      ∃ (Y : Type) (mY : MetricSpace Y), letI := mY
      ∃ (y : Y) (e : C ≃ᵢ WithLp 2 (ℝ × Y)),
        e (sphereCylinderRechartDiffeomorph (slimSphereLine 0)) =
          WithLp.toLp 2 ((0 : ℝ), y) ∧ ∀ a b : Y, dist a b ≤ 10 ^ 3 * Δ := by
  obtain ⟨hproper, hcomp, hsegments⟩ := model_clauses_of_sectional_nonneg
    slimSphereMetric slimSphereMetricNorm slimSphereMetric_sectional_nonneg
  obtain ⟨D, hD, hb⟩ := slimSphere_factor_bound
  let Y := {x : M // DifferentialGeometry.Geometry.Comparison.lineCoordinate slimSphereLine x = 0}
  let y : Y := ⟨slimSphereLine 0,
    DifferentialGeometry.Geometry.Comparison.lineCoordinate_apply_isometry slimSphereLine_isometry 0⟩
  let e₀ := DifferentialGeometry.Geometry.Comparison.lineSplitting hcomp slimSphereLine_isometry hsegments
  let e := slimSphereThreeIsometry.trans e₀
  have height (x : Y) : |x.val.2| ≤ D := by
    have hc := (DifferentialGeometry.Geometry.Comparison.lipschitzWith_lineCoordinate hcomp
      slimSphereLine_isometry).dist_le_mul x.val (slimSphereLine x.val.2)
    have hd := slimSphere_dist_upper D hD hb x.val (slimSphereLine x.val.2)
    rw [x.property, DifferentialGeometry.Geometry.Comparison.lineCoordinate_apply_isometry
      slimSphereLine_isometry, Real.dist_eq, zero_sub, abs_neg] at hc
    simp only [NNReal.coe_one, one_mul] at hc
    exact hc.trans (by simpa only [slimSphereLine, sub_self, abs_zero, add_zero] using hd)
  let Δ := max 1 (3 * D)
  refine ⟨Δ, le_max_left _ _, Y, inferInstance, y, e, ?_, ?_⟩
  · change e₀ (sphereCylinderRechartDiffeomorph.symm
      (sphereCylinderRechartDiffeomorph (slimSphereLine 0))) = _
    rw [sphereCylinderRechartDiffeomorph.symm_apply_apply]
    exact DifferentialGeometry.Geometry.Comparison.lineSplitting_apply_line hcomp slimSphereLine_isometry hsegments 0
  · intro a b
    have hu := slimSphere_dist_upper D hD hb a.val b.val
    have hab : |a.val.2 - b.val.2| ≤ |a.val.2| + |b.val.2| := abs_sub a.val.2 b.val.2
    change dist a.val b.val ≤ _
    have hΔ : 1 ≤ Δ := le_max_left _ _
    have hDΔ : 3 * D ≤ Δ := le_max_right _ _
    nlinarith [height a, height b]

end DifferentialGeometry.Geometry.Collapse
