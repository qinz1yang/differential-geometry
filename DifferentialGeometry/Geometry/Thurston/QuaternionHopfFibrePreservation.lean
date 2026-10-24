import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Smooth
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ClassicalEquation
import DifferentialGeometry.Analysis.Sobolev.Chart.Regularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.SmoothStrongPair
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.StrongSpectral
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.SmallC0
import DifferentialGeometry.Geometry.Bundle.LocalFramePullback
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.CenteredJetBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Compact
import DifferentialGeometry.Geometry.Comparison.Distance.LocalSegmentSmoothness
import DifferentialGeometry.Geometry.Curvature.UniversalCover
import DifferentialGeometry.Analysis.Calculus.CalculusBackground
import DifferentialGeometry.Geometry.Neck.SpatialNeckBusemannDiameter
import DifferentialGeometry.Geometry.Metric.EndChart
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Order.Interval.Set.IsoIoo
import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassReduction
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegment
import DifferentialGeometry.Geometry.Measure.Area.WeakBoundaryCompetitors
import DifferentialGeometry.Geometry.Metric.Comparison.PathLength
import DifferentialGeometry.Geometry.Metric.Sphere.TwoDimensionalQuotient
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.FirstVariation
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.ConductivityStream
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.RegularizedMetric
import DifferentialGeometry.Geometry.Thurston.QuaternionAmbientHopf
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
import DifferentialGeometry.Geometry.Thurston.QuaternionSphereActions
import DifferentialGeometry.Geometry.Thurston.SphericalScrew
import DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.CliffordCoordinates
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HopfSphere
import DifferentialGeometry.Topology.ThreeManifold.StandardSphere

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.QuaternionProjective
open DifferentialGeometry.Geometry.QuaternionAmbientHopf
open scoped Manifold ContDiff

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace DifferentialGeometry.Geometry.QuaternionHopfFibre

def ambientHopfToHopfS3Reflection (v : E3) : E3 := !₂[v 0, -v 1, v 2]

theorem ambientHopf_hopfS3_reflection (x : E4) :
    ambientHopf x = ambientHopfToHopfS3Reflection (hopfS3 x) := by
  have hbase : quaternionHopfBase (s3Quat x) =
      ambientHopfToHopfS3Reflection (hopfS3 x) := by
    rfl
  have h := ambientHopf_s3Quat (s3Quat x)
  have hx : s3Quat.symm (s3Quat x) = x := s3Quat.symm_apply_apply x
  rw [hx] at h
  exact h.trans hbase

theorem ambientHopfToHopfS3Reflection_injective :
    Function.Injective ambientHopfToHopfS3Reflection := by
  intro x y h
  have h0 := congrArg (fun z : E3 => z 0) h
  have h1 := congrArg (fun z : E3 => z 1) h
  have h2 := congrArg (fun z : E3 => z 2) h
  ext i
  fin_cases i
  · simpa [ambientHopfToHopfS3Reflection] using h0
  · simpa [ambientHopfToHopfS3Reflection] using h1
  · simpa [ambientHopfToHopfS3Reflection] using h2

theorem quaternionEightHopfS3Action (q : QuaternionGroup 2) (x : E4) :
    hopfS3 ((quaternionEightSpaceFormEquiv q).val x) =
      quatRotate (quaternionEightHom q) (hopfS3 x) := by
  have hγ : (quaternionEightSpaceFormEquiv q).val =
      quaternionLeftHom (quaternionEightHom q) := rfl
  rw [hγ]
  change hopfS3 (s3Act (quaternionEightHom q, 1) x) = _
  exact hopfS3_s3Act (quaternionEightHom q, 1) x

theorem quaternionEightHopfFibresPreserved (q : QuaternionGroup 2)
    (x y : SphereCarrier.{0}) (hxy : hopfMap x = hopfMap y) :
    hopfMap (standardThreeSphereLiftDiffeomorph.{0}
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
        (quaternionEightSpaceFormEquiv q).val (sphereDownPoint x))) =
    hopfMap (standardThreeSphereLiftDiffeomorph.{0}
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
        (quaternionEightSpaceFormEquiv q).val (sphereDownPoint y))) := by
  have hdown := congrArg (fun v : SphereTwoLift.{0} => (v.down : E3)) hxy
  rw [hopfMap_ambient x, hopfMap_ambient y] at hdown
  have hS3 : hopfS3 (sphereDownPoint x) = hopfS3 (sphereDownPoint y) := by
    apply ambientHopfToHopfS3Reflection_injective
    calc
      ambientHopfToHopfS3Reflection (hopfS3 (sphereDownPoint x)) =
          ambientHopf (sphereDownPoint x) :=
        (ambientHopf_hopfS3_reflection _).symm
      _ = ambientHopf (sphereDownPoint y) := hdown
      _ = ambientHopfToHopfS3Reflection (hopfS3 (sphereDownPoint y)) :=
        ambientHopf_hopfS3_reflection _
  have hactx := quaternionEightHopfS3Action q (sphereDownPoint x)
  have hacty := quaternionEightHopfS3Action q (sphereDownPoint y)
  have hAmbient :
      ambientHopf ((quaternionEightSpaceFormEquiv q).val (sphereDownPoint x)) =
        ambientHopf ((quaternionEightSpaceFormEquiv q).val (sphereDownPoint y)) := by
    calc
      ambientHopf ((quaternionEightSpaceFormEquiv q).val (sphereDownPoint x)) =
          ambientHopfToHopfS3Reflection
            (quatRotate (quaternionEightHom q) (hopfS3 (sphereDownPoint x))) := by
              rw [ambientHopf_hopfS3_reflection, hactx]
      _ = ambientHopfToHopfS3Reflection
            (quatRotate (quaternionEightHom q) (hopfS3 (sphereDownPoint y))) :=
              congrArg (fun z => ambientHopfToHopfS3Reflection
                (quatRotate (quaternionEightHom q) z)) hS3
      _ = ambientHopf
            ((quaternionEightSpaceFormEquiv q).val (sphereDownPoint y)) := by
              rw [ambientHopf_hopfS3_reflection, hacty]
  apply ULift.ext
  apply Subtype.ext
  rw [hopfMap_lift_ambient, hopfMap_lift_ambient]
  exact hAmbient

theorem quaternionEightSpaceForm_hopfFibrePreserving :
    ∀ (γ : quaternionEightSpaceForm.group) (x y : SphereCarrier.{0}),
      hopfMap x = hopfMap y →
      hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) γ.val (sphereDownPoint x))) =
      hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) γ.val (sphereDownPoint y))) := by
  intro γ x y hxy
  obtain ⟨q, hq⟩ := quaternionEightSpaceFormEquiv.surjective γ
  rw [← hq]
  exact quaternionEightHopfFibresPreserved q x y hxy

end DifferentialGeometry.Geometry.QuaternionHopfFibre
