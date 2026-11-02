import Mathlib.Topology.MetricSpace.Completion
import DifferentialGeometry.Geometry.Curvature.ConformalScalar
import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.EffectiveSourceRegularity
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Schauder.Holder.Composition
import DifferentialGeometry.Analysis.Sobolev.Chart.Regularity
import DifferentialGeometry.Analysis.Sobolev.Solutions.SobolevToCinftyRep
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.SmoothStrongPair
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.StrongSpectral
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.SmallC0
import DifferentialGeometry.Geometry.Bundle.LocalFramePullback
import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.CenteredJetBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Compact
import DifferentialGeometry.Geometry.Comparison.Distance.LocalSegmentSmoothness
import DifferentialGeometry.Geometry.Curvature.UniversalCover
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PullbackConnectionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.CoordinateJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.AncientRankOne
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.LaplacianBoundScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorKernel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.FullyPulledDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureModelBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaModelCurvatureWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarLaplacianJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonReflexive
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructureHonest
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SameManifoldWindowCompactness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersNeckEndScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointBufferedCanonical
import DifferentialGeometry.Geometry.Curvature.HighCurvatureModelWitnesses
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabClosedMetricEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingSeparation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessNormContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingNullPlane
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackSelectedInjectivity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalAncientFlowCompactnessLowDimension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TimeJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedZeroComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Measure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointHamiltonJacobiAE
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostDistanceSlope
import DifferentialGeometry.Geometry.Neck.SpatialNeckBusemannDiameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Span
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FlowBall.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Local
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegment
import DifferentialGeometry.Geometry.Metric.Comparison.PathLength
import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
import DifferentialGeometry.Geometry.Metric.Distance.LocalPullCompactness
import DifferentialGeometry.Geometry.Metric.Sphere.TwoDimensionalQuotient
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
import DifferentialGeometry.Topology.Compactness.ProductChartBand
import DifferentialGeometry.Topology.Covering.EmbeddedLift
import DifferentialGeometry.Topology.Embedding.Compact
import DifferentialGeometry.Topology.LoopSpace.UniformSmoothing
import DifferentialGeometry.Topology.Manifold.AffineBallTransport
import DifferentialGeometry.Topology.Manifold.BallChartModelIsotopy
import DifferentialGeometry.Topology.Manifold.BallChartStraightening
import DifferentialGeometry.Topology.Manifold.CollarFamily
import DifferentialGeometry.Topology.Manifold.Orientation.SurfaceFrame
import DifferentialGeometry.Topology.Manifold.RelativeCollar
import DifferentialGeometry.Topology.Morse.HalfSpaceModel
import DifferentialGeometry.Topology.VanKampen.BoundaryCollarOrientation
import DifferentialGeometry.Geometry.Operator.Cylinder
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornEndFrontier
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NecksFlip

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold ThreeSpaceModel ∞ W]
  [SigmaCompactSpace W]

omit [SigmaCompactSpace W] in
theorem not_completeSpace_of_nonempty_finiteHorn {g : SmoothRiemannianMetric ThreeSpaceModel W}
    (h : Nonempty (FiniteHorn g)) : ¬ CompleteSpace W := by
  rintro hcomplete
  obtain ⟨H⟩ := h
  let e : UniformSpace.Completion W → W := UniformSpace.Completion.extension id
  have hcoe : ∀ x : W, e (x : UniformSpace.Completion W) = x := fun x =>
    UniformSpace.Completion.extension_coe uniformContinuous_id x
  have hfix : (fun z : UniformSpace.Completion W =>
      ((e z : W) : UniformSpace.Completion W)) = id :=
    DenseRange.equalizer UniformSpace.Completion.denseRange_coe
      ((UniformSpace.Completion.uniformContinuous_coe W).continuous.comp
        (UniformSpace.Completion.continuous_extension (f := id)))
      continuous_id (funext fun x => by simpa using hcoe x)
  exact H.endpoint_missing (e H.endpoint) (congrFun hfix H.endpoint)

omit [SigmaCompactSpace W] in
theorem not_nonempty_finiteHorn_of_completeSpace [CompleteSpace W]
    {g : SmoothRiemannianMetric ThreeSpaceModel W} : ¬ Nonempty (FiniteHorn g) :=
  fun h => not_completeSpace_of_nonempty_finiteHorn h inferInstance

omit [SigmaCompactSpace W] in
theorem exists_axial_metricScalarAt_gt {g : SmoothRiemannianMetric ThreeSpaceModel W} (H : FiniteHorn g)
    (C : ℝ) : ∃ s ∈ Set.Ioc 0 H.axial.length, C < metricScalarAt g (H.axial.point s) := by
  obtain ⟨i, hi⟩ := H.curvature_diverges C
  obtain ⟨d, hd, hdle, htail⟩ := H.cofinal_axial i
  exact ⟨d / 2, ⟨by linarith, by linarith⟩, hi _ (htail _ ⟨by linarith, by linarith⟩)⟩

omit [SigmaCompactSpace W] in
theorem exists_metricScalarAt_gt_of_nonempty_finiteHorn {g : SmoothRiemannianMetric ThreeSpaceModel W}
    (h : Nonempty (FiniteHorn g)) (C : ℝ) : ∃ x : W, C < metricScalarAt g x := by
  obtain ⟨H⟩ := h
  obtain ⟨s, _hs, hsc⟩ := exists_axial_metricScalarAt_gt H C
  exact ⟨H.axial.point s, hsc⟩

def hornHeightProfile (delta : ℝ) : ℝ → ℝ :=
  fun s => -delta * s

theorem contDiff_hornHeightProfile (delta : ℝ) : ContDiff ℝ ∞ (hornHeightProfile delta) := by
  unfold hornHeightProfile
  fun_prop

theorem deriv_hornHeightProfile (delta : ℝ) :
    deriv (hornHeightProfile delta) = fun _ => -delta := by
  funext s
  change deriv (fun t : ℝ => (-delta) * t) s = -delta
  have h := ((hasDerivAt_id s).const_mul (-delta)).deriv
  rw [mul_one] at h
  exact h

def conformalCylinderMetric (delta : ℝ) : SmoothRiemannianMetric CylinderModel Cylinder :=
  conformalMetricOfContDiff (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
    (fun y : Cylinder => hornHeightProfile delta y.2)
    ((contDiff_hornHeightProfile delta).contMDiff.comp contMDiff_snd)

theorem metricScalarAt_conformalCylinderMetric (delta : ℝ) (x : Cylinder) :
    metricScalarAt (conformalCylinderMetric delta) x =
      Real.exp (2 * delta * x.2) * (1 - 2 * delta ^ 2) := by
  have hcyl : roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2) =
      cylinderMetric (scaleMetric 2 (by norm_num)
        (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))) :=
    rfl
  have hlap : ΔG (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
      ⟨fun y : Cylinder => hornHeightProfile delta y.2,
        (contDiff_hornHeightProfile delta).contMDiff.comp contMDiff_snd⟩ x = 0 := by
    rw [hcyl]
    rw [laplaceBeltrami_comp_height_cylinderMetric (g := scaleMetric 2 (by norm_num)
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
      (hf := contDiff_hornHeightProfile delta) x, deriv_hornHeightProfile delta]
    simp
  have hgrad : (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x
      (gradFun (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
        (fun y : Cylinder => hornHeightProfile delta y.2) x)
      (gradFun (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
        (fun y : Cylinder => hornHeightProfile delta y.2) x) = delta ^ 2 := by
    rw [hcyl]
    rw [inner_gradFun_comp_height_cylinderMetric (g := scaleMetric 2 (by norm_num)
      (DifferentialGeometry.Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)))
      (hf := contDiff_hornHeightProfile delta) x, deriv_hornHeightProfile delta]
    ring
  rw [conformalCylinderMetric,
    metricScalarAt_conformalMetric_three _ _ _ Topology.ThreeManifold.GraphManifold.finrank_neckSpace x,
    metricScalarAt_roundCylinderModel_eq_one x, hlap, hgrad]
  simp only [hornHeightProfile]
  ring_nf

theorem metricScalarAt_conformalCylinderMetric_pos {delta : ℝ} (hdelta : delta ^ 2 < 1 / 2)
    (x : Cylinder) : 0 < metricScalarAt (conformalCylinderMetric delta) x := by
  rw [metricScalarAt_conformalCylinderMetric]
  exact mul_pos (Real.exp_pos _) (by linarith)

theorem metricScalarAt_mul_inner_conformalCylinderMetric (delta : ℝ) (x : Cylinder)
    (v w : TangentSpace CylinderModel x) :
    metricScalarAt (conformalCylinderMetric delta) x *
        (conformalCylinderMetric delta).inner x v w =
      (1 - 2 * delta ^ 2) *
        (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
  have hinner : (conformalCylinderMetric delta).inner x v w =
      Real.exp (-(2 * delta * x.2)) *
        (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
    rw [conformalCylinderMetric, conformalMetricOfContDiff_inner]
    simp only [hornHeightProfile]
    rw [show 2 * (-delta * x.2) = -(2 * delta * x.2) by ring]
  have hexp : Real.exp (2 * delta * x.2) * Real.exp (-(2 * delta * x.2)) = 1 := by
    rw [← Real.exp_add, show 2 * delta * x.2 + -(2 * delta * x.2) = 0 by ring, Real.exp_zero]
  rw [metricScalarAt_conformalCylinderMetric, hinner]
  calc Real.exp (2 * delta * x.2) * (1 - 2 * delta ^ 2) *
        (Real.exp (-(2 * delta * x.2)) *
          (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w)
      = (1 - 2 * delta ^ 2) *
          (Real.exp (2 * delta * x.2) * Real.exp (-(2 * delta * x.2))) *
            (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
        ring
    _ = (1 - 2 * delta ^ 2) *
          (roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
        rw [hexp]
        ring

theorem exists_metricScalarAt_conformalCylinderMetric_gt {delta : ℝ} (hdelta : 0 < delta)
    (hsmall : delta ^ 2 < 1 / 2) (C : ℝ) :
    ∃ x : Cylinder, C < metricScalarAt (conformalCylinderMetric delta) x := by
  have hpos : 0 < 1 - 2 * delta ^ 2 := by linarith
  obtain ⟨p⟩ : Nonempty (Sphere 2) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  refine ⟨(p, Real.log (max (C / (1 - 2 * delta ^ 2)) 0 + 1) / (2 * delta)), ?_⟩
  rw [metricScalarAt_conformalCylinderMetric]
  have hexp : Real.exp (2 * delta * (Real.log (max (C / (1 - 2 * delta ^ 2)) 0 + 1) /
      (2 * delta))) = max (C / (1 - 2 * delta ^ 2)) 0 + 1 := by
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * delta ≠ 0), Real.exp_log]
    linarith [le_max_right (C / (1 - 2 * delta ^ 2)) (0 : ℝ)]
  rw [hexp]
  have hlt : C / (1 - 2 * delta ^ 2) < max (C / (1 - 2 * delta ^ 2)) 0 + 1 := by
    linarith [le_max_left (C / (1 - 2 * delta ^ 2)) (0 : ℝ)]
  have := mul_lt_mul_of_pos_right hlt hpos
  rwa [div_mul_cancel₀ C (ne_of_gt hpos)] at this

theorem not_scalarBoundedAbove_conformalCylinderMetric {delta : ℝ} (hdelta : 0 < delta)
    (hsmall : delta ^ 2 < 1 / 2) : ¬ ScalarBoundedAbove (conformalCylinderMetric delta) := by
  rintro ⟨C, hC⟩
  obtain ⟨x, hx⟩ := exists_metricScalarAt_conformalCylinderMetric_gt hdelta hsmall C
  exact absurd (hC x) (not_le.mpr hx)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
