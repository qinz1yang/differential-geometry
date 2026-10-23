import Mathlib.Tactic
import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Smooth
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ClassicalEquation
import DifferentialGeometry.Analysis.Sobolev.Chart.Regularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.SmoothStrongPair
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.StrongSpectral
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.SmallC0
import DifferentialGeometry.Bundle.LocalFramePullback
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.QuadraticBounds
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
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductCurveShortTime
import DifferentialGeometry.Analysis.Calculus.CalculusBackground
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaModelCurvatureWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarLaplacianJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CoOrientedNeckChainReflection
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EndChartTipSideDiameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersRadialNesting
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersNeckEndScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointBufferedCanonical
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabClosedMetricEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessComparisonTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialFiniteCapFrontier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalScalarAncientLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingSeparation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelRestriction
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
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.JacobiMinimality
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Span
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FlowBall.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardFirstTimeJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Local
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullbackCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.ExtinctionCriterion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.EndNeckContractReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.PositiveComponentSpaceForm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Jacobian.LocalRepresentation
import DifferentialGeometry.Geometry.Metric.EndChart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricConclusions
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Order.Interval.Set.IsoIoo
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCarrierCoreCapCoverFrontier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PuncturedCoreComponent
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplicityFrontierReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCoreHalfSpaceModel
import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryContinuation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryMetricEventMetricAlignment
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckChainAxialArms
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreExtinctionTimeBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabContinuationDeepInside
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalConnectedCore
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalRetainedVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UncutDiscardedClassification
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegment
import DifferentialGeometry.Geometry.Measure.Area.WeakBoundaryCompetitors
import DifferentialGeometry.Geometry.Metric.Comparison.PathLength
import DifferentialGeometry.Geometry.Metric.Sphere.TwoDimensionalQuotient
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.FirstVariation
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.ConductivityStream
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.RegularizedMetric
import DifferentialGeometry.Geometry.Thurston.QuaternionProjectiveHopf
import DifferentialGeometry.Topology.Compactness.ProductChartBand
import DifferentialGeometry.Topology.Covering.EmbeddedLift
import DifferentialGeometry.Topology.Homology.RayComplementCoverEvaluation
import DifferentialGeometry.Topology.LoopSpace.FamilySphere
import DifferentialGeometry.Topology.LoopSpace.RegularBounds
import DifferentialGeometry.Topology.LoopSpace.RegularTopology
import DifferentialGeometry.Topology.Manifold.ClosedBallInducedBoundaryOrientation
import DifferentialGeometry.Topology.Manifold.Orientation.SurfaceFrame
import DifferentialGeometry.Topology.Manifold.PositiveCylinderAnnulus
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingInterior
import DifferentialGeometry.Topology.Manifold.SphereCylinderAnnulus
import DifferentialGeometry.Topology.Manifold.StereographicCylinder
import DifferentialGeometry.Topology.Morse.HalfSpaceModel
import DifferentialGeometry.Topology.PiecewiseLinear.BallPairSimplex
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDiskPersistence
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryLinkDirections
import DifferentialGeometry.Topology.PiecewiseLinear.CircleSolidTorus
import DifferentialGeometry.Topology.PiecewiseLinear.CompactRelativeApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.FoldCrossing
import DifferentialGeometry.Topology.PiecewiseLinear.LevelConvexification
import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFiniteHomeomorphTower
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryPush
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarCoordinates
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.DoubleBoundaryPush
import DifferentialGeometry.Topology.PiecewiseLinear.PLCellBoundaryHoledChart
import DifferentialGeometry.Topology.PiecewiseLinear.ParametricTriangleHeightCut
import DifferentialGeometry.Topology.PiecewiseLinear.TubeApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.BandForbiddenBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.CollaredFillingIntersection
import DifferentialGeometry.Topology.PiecewiseLinear.Section34CollaredSheetAnnuliActual
import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCircleCells
import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCircleCore
import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCircleLinks
import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCircleSides
import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalStripCrosscuts
import DifferentialGeometry.Topology.PiecewiseLinear.FillingFaceAnnuli
import DifferentialGeometry.Topology.PiecewiseLinear.LocalResidualCells
import DifferentialGeometry.Topology.PiecewiseLinear.NullMeridianReturningDisk
import DifferentialGeometry.Topology.PiecewiseLinear.PiercingConfiguration
import DifferentialGeometry.Topology.PiecewiseLinear.PiercingDiskMotion
import DifferentialGeometry.Topology.PiecewiseLinear.SeamAnnulusExtensionChart
import DifferentialGeometry.Topology.PiecewiseLinear.SeamBaseArcs
import DifferentialGeometry.Topology.PiecewiseLinear.SeamCoordinateAlignment
import DifferentialGeometry.Topology.PiecewiseLinear.SecondMotionCarriers
import DifferentialGeometry.Topology.PiecewiseLinear.SmallRegularNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.SphereDiskCancellation
import DifferentialGeometry.Topology.PiecewiseLinear.ThreeCrossingModel
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexSlabDeletion
import DifferentialGeometry.Topology.PiecewiseLinear.Smoothing
import DifferentialGeometry.Topology.PiecewiseLinear.TransitionSubdivisionOnOverlap
import DifferentialGeometry.Topology.PiecewiseLinear.VertexSectionRegularity
import DifferentialGeometry.Topology.ThreeManifold.CutCapCollaredQuotientGluing
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPants
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Transport
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreAmbientSmooth
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapNeckManifold
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCutCapGeometry
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FullRetainedUnchangedLocus
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedOpenPropagation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarrierFrontierWeb
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetFormula
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityMeasure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Persistence.TimeSpan
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCorePuncturedFrontier

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.QuaternionProjectiveX127
open scoped Manifold ContDiff

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace DifferentialGeometry.Geometry.QuaternionAmbientHopfX127

def quaternionHopfBase_X127 (z : Quaternion ℝ) : E3 :=
  !₂[(z * DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 *
      star z).imI,
    -(z * DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 *
      star z).imJ,
    (z * DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 *
      star z).imK]

theorem ambientHopf_s3Quat_X127 (z : Quaternion ℝ) :
    DifferentialGeometry.Geometry.QuaternionProjectiveX127.ambientHopf_X127 (s3Quat.symm z) =
      quaternionHopfBase_X127 z := by
  change DifferentialGeometry.Geometry.QuaternionProjectiveX127.ambientHopf_X127
      (!₂[z.re, -z.imK, z.imJ, -z.imI]) = quaternionHopfBase_X127 z
  ext i
  fin_cases i <;>
    simp [DifferentialGeometry.Geometry.QuaternionProjectiveX127.ambientHopf_X127,
      quaternionHopfBase_X127,
      DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127] <;> ring

theorem quaternionHopfBase_right_normalizer_X127 (z r : Quaternion ℝ)
    (h : r * DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 * star r =
          DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 ∨
      r * DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 * star r =
          -DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127) :
    quaternionHopfBase_X127 (z * r) = quaternionHopfBase_X127 z ∨
      quaternionHopfBase_X127 (z * r) = -quaternionHopfBase_X127 z := by
  have hfactor :
      (z * r) * DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 *
          star (z * r) =
        z * (r * DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 *
          star r) * star z := by
    rw [star_mul]
    noncomm_ring
  rcases h with h | h
  · left
    unfold quaternionHopfBase_X127
    rw [hfactor, h]
  · right
    unfold quaternionHopfBase_X127
    rw [hfactor, h]
    ext i
    fin_cases i <;> simp

theorem quaternionEightAmbientHopf_invariant_or_neg_X127 (q : QuaternionGroup 2)
    (x : E4) :
    DifferentialGeometry.Geometry.QuaternionProjectiveX127.ambientHopf_X127
        (DifferentialGeometry.Geometry.QuaternionProjectiveX127.conjugateAmbient_X127
          ((quaternionEightSpaceFormEquiv q).val x)) =
        DifferentialGeometry.Geometry.QuaternionProjectiveX127.ambientHopf_X127
          (DifferentialGeometry.Geometry.QuaternionProjectiveX127.conjugateAmbient_X127 x) ∨
      DifferentialGeometry.Geometry.QuaternionProjectiveX127.ambientHopf_X127
        (DifferentialGeometry.Geometry.QuaternionProjectiveX127.conjugateAmbient_X127
          ((quaternionEightSpaceFormEquiv q).val x)) =
        -DifferentialGeometry.Geometry.QuaternionProjectiveX127.ambientHopf_X127
          (DifferentialGeometry.Geometry.QuaternionProjectiveX127.conjugateAmbient_X127 x) := by
  let qh : Quaternion ℝ := quaternionEightHom q
  let z : Quaternion ℝ := star (s3Quat x)
  let r : Quaternion ℝ := star qh
  have hγ : (quaternionEightSpaceFormEquiv q).val =
      quaternionLeftHom (quaternionEightHom q) := rfl
  have hconj :
      s3Quat (DifferentialGeometry.Geometry.QuaternionProjectiveX127.conjugateAmbient_X127
        ((quaternionEightSpaceFormEquiv q).val x)) =
      star (s3Quat x) * star (quaternionEightHom q : Quaternion ℝ) := by
    rw [DifferentialGeometry.Geometry.QuaternionProjectiveX127.conjugateAmbient_quaternion_X127,
      hγ, quaternionLeftHom_apply, star_mul]
  have hpoint :
      DifferentialGeometry.Geometry.QuaternionProjectiveX127.conjugateAmbient_X127
          ((quaternionEightSpaceFormEquiv q).val x) =
        s3Quat.symm
          (star (s3Quat x) * star (quaternionEightHom q : Quaternion ℝ)) := by
    apply s3Quat.injective
    rw [s3Quat.apply_symm_apply]
    exact hconj
  have hx : DifferentialGeometry.Geometry.QuaternionProjectiveX127.conjugateAmbient_X127 x =
      s3Quat.symm (star (s3Quat x)) := by
    apply s3Quat.injective
    rw [s3Quat.apply_symm_apply]
    exact DifferentialGeometry.Geometry.QuaternionProjectiveX127.conjugateAmbient_quaternion_X127 x
  have haxis :=
    DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHom_star_normalizes_hopf_axis_X127 q
  have hnorm :
      r * DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 * star r =
          DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 ∨
        r * DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 * star r =
          -DifferentialGeometry.Geometry.QuaternionProjectiveX127.quaternionEightHopfAxis_X127 := by
    simpa [r, qh] using haxis
  rw [hpoint, hx, ambientHopf_s3Quat_X127, ambientHopf_s3Quat_X127]
  simpa [z, r, qh] using quaternionHopfBase_right_normalizer_X127 z r hnorm

theorem quaternionEightProjectedHopf_invariant_X127 (q : QuaternionGroup 2)
    (x : Metric.sphere (0 : E4) 1) :
    projectedHopf_X127
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
        (quaternionEightSpaceFormEquiv q).val x) = projectedHopf_X127 x := by
  have hpoly := quaternionEightAmbientHopf_invariant_or_neg_X127 q (x : E4)
  change realProjectivePlaneQuotientMap
      (hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient_X127
          (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
            (quaternionEightSpaceFormEquiv q).val x)))).down =
    realProjectivePlaneQuotientMap
      (hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient_X127 x))).down
  apply realProjectivePlaneQuotientMap_eq_iff.mpr
  rcases hpoly with h | h
  · left
    apply Subtype.ext
    rw [hopfMap_lift_ambient_X127, hopfMap_lift_ambient_X127]
    simpa only [DifferentialGeometry.Geometry.sphereDiffeo_coe] using h
  · right
    rw [hopfMap_lift_ambient_X127, hopfMap_lift_ambient_X127]
    simpa only [DifferentialGeometry.Geometry.sphereDiffeo_coe] using h

noncomputable def quaternionEightProjectedHopf_X127 :
    quaternionEightSpaceForm.Orbit → RealProjectivePlane :=
  Quotient.lift projectedHopf_X127 (by
    intro x y hxy
    have hprojection : quaternionEightSpaceForm.projection x =
        quaternionEightSpaceForm.projection y := Quotient.sound hxy
    obtain ⟨γ, hγ⟩ :=
      (quaternionEightSpaceForm.projection_eq_iff x y).mp hprojection
    obtain ⟨q, hq⟩ := quaternionEightSpaceFormEquiv.surjective γ
    rw [← hγ, ← hq]
    exact (quaternionEightProjectedHopf_invariant_X127 q x).symm)

theorem quaternionEightProjectedHopf_projection_X127
    (x : Metric.sphere (0 : E4) 1) :
    quaternionEightProjectedHopf_X127 (quaternionEightSpaceForm.projection x) =
      projectedHopf_X127 x := rfl

theorem quaternionEightProjectedHopf_smooth_X127 :
    ContMDiff (𝓡 3) (𝓡 2) ∞ quaternionEightProjectedHopf_X127 := by
  apply IsLocalDiffeomorph.contMDiff_of_comp_of_surjective
    quaternionEightSpaceForm.projection_isLocalDiffeomorph
    quaternionEightSpaceForm.projection_surjective
    ?_
  have hfactor :
      quaternionEightProjectedHopf_X127 ∘ quaternionEightSpaceForm.projection =
        projectedHopf_X127 := by
    funext x
    exact quaternionEightProjectedHopf_projection_X127 x
  rw [hfactor]
  exact projectedHopf_smooth_X127

theorem quaternionEightProjectedHopf_surjective_X127 :
    Function.Surjective quaternionEightProjectedHopf_X127 := by
  intro y
  obtain ⟨x, hx⟩ := projectedHopf_surjective_X127 y
  exact ⟨quaternionEightSpaceForm.projection x,
    (quaternionEightProjectedHopf_projection_X127 x).trans hx⟩

end DifferentialGeometry.Geometry.QuaternionAmbientHopfX127
