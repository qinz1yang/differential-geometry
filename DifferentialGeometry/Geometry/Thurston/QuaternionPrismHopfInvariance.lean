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
import DifferentialGeometry.Geometry.Thurston.QuaternionPrismActions
import DifferentialGeometry.Geometry.Thurston.QuaternionPrismAxisSign
import DifferentialGeometry.Geometry.Thurston.QuaternionPrismHopfRotate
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
import DifferentialGeometry.Geometry.Thurston.QuaternionProjectiveHopf
import DifferentialGeometry.Geometry.Thurston.QuaternionSphereActions
import DifferentialGeometry.Geometry.Thurston.SphericalScrew
import DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction
import DifferentialGeometry.Topology.ProjectiveSpace.Real
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HopfSphere
import DifferentialGeometry.Topology.ThreeManifold.StandardSphere

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.QuaternionPrism
open DifferentialGeometry.Geometry.QuaternionPrismAxisSign
open DifferentialGeometry.Geometry.QuaternionPrismHopfRotate
open DifferentialGeometry.Geometry.QuaternionProjective
open DifferentialGeometry.Geometry.QuaternionAmbientHopf
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.QuaternionPrismHopfInvariance

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "QH" => Quaternion ℝ
local notation "UQ" => unitary (Quaternion ℝ)

def rotateAmbient : E4 ≃ₗᵢ[ℝ] E4 := quaternionLeftHom rotateUnit

def imaginaryVector (z : QH) : E3 := !₂[z.imI, -z.imJ, z.imK]

theorem imaginaryVector_neg (z : QH) :
    imaginaryVector (-z) = -imaginaryVector z := by
  ext i
  fin_cases i <;> simp [imaginaryVector]

def axisBase (q : QH) : E3 :=
  imaginaryVector (star q * axisI * q)

def prismProjectedHopfCover
    (x : Metric.sphere (0 : E4) 1) : RealProjectivePlane :=
  projectedHopf
    (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient x)

theorem axisBase_leftAction (g : UQ) (q : QH)
    (h : star (g : QH) * axisI * (g : QH) = axisI ∨
      star (g : QH) * axisI * (g : QH) = -axisI) :
    axisBase ((g : QH) * q) = axisBase q ∨
      axisBase ((g : QH) * q) = -axisBase q := by
  rcases h with h | h
  · left
    unfold axisBase
    exact congrArg imaginaryVector (calc
      star ((g : QH) * q) * axisI * ((g : QH) * q) =
          star q * (star (g : QH) * axisI * (g : QH)) * q := by
            rw [star_mul]
            noncomm_ring
      _ = star q * axisI * q := by rw [h])
  · right
    unfold axisBase
    have hq : star ((g : QH) * q) * axisI * ((g : QH) * q) =
        -(star q * axisI * q) := by
      calc
        star ((g : QH) * q) * axisI * ((g : QH) * q) =
            star q * (star (g : QH) * axisI * (g : QH)) * q := by
              rw [star_mul]
              noncomm_ring
        _ = star q * (-axisI) * q := by rw [h]
        _ = -(star q * axisI * q) := by noncomm_ring
    calc
      imaginaryVector
          (star ((g : QH) * q) * axisI * ((g : QH) * q)) =
        imaginaryVector (-(star q * axisI * q)) :=
          congrArg imaginaryVector hq
      _ = -imaginaryVector (star q * axisI * q) :=
        imaginaryVector_neg _

theorem rotatedHopfVector (x : Metric.sphere (0 : E4) 1) :
    ((hopfMap (standardThreeSphereLiftDiffeomorph.{0}
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient x)))).down :
      E3) = axisBase (s3Quat x) := by
  let y := DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient x
  have hrot : s3Quat (y : E4) =
      (rotateUnit : QH) * s3Quat x := by
    change s3Quat (quaternionLeftHom rotateUnit (x : E4)) = _
    exact quaternionLeftHom_apply rotateUnit (x : E4)
  have hy : s3Quat (conjugateAmbient (y : E4)) =
      star ((rotateUnit : QH) * s3Quat x) := by
    rw [conjugateAmbient_quaternion, hrot]
  have hpoint : conjugateAmbient (y : E4) =
      s3Quat.symm (star ((rotateUnit : QH) * s3Quat x)) := by
    apply s3Quat.injective
    rw [s3Quat.apply_symm_apply]
    exact hy
  calc
    _ = ambientHopf (conjugateAmbient (y : E4)) := hopfMap_lift_ambient
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient y)
    _ = quaternionHopfBase
          (star ((rotateUnit : QH) * s3Quat x)) := by
      rw [hpoint]
      exact ambientHopf_s3Quat _
    _ = axisBase (s3Quat x) := by
      unfold quaternionHopfBase axisBase
      exact congrArg imaginaryVector (calc
        star ((rotateUnit : QH) * s3Quat x) *
            quaternionEightHopfAxis *
            star (star ((rotateUnit : QH) * s3Quat x)) =
          star (s3Quat x) * (star (rotateUnit : QH) *
            quaternionEightHopfAxis * (rotateUnit : QH)) * s3Quat x := by
              simp only [star_mul, star_star]
              noncomm_ring
        _ = star (s3Quat x) * axisI * s3Quat x := by
          rw [rotate_axis])

theorem prismProjectedHopfCover_invariant (n : ℕ) [NeZero n]
    (q : QuaternionGroup n) (x : Metric.sphere (0 : E4) 1) :
    prismProjectedHopfCover
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
          (quaternionLeftHom (value n q)) x) =
      prismProjectedHopfCover x := by
  have haxis := value_normalizes_axisI n q
  have hbase := axisBase_leftAction (value n q) (s3Quat x) haxis
  have hact : s3Quat
      ((DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
        (quaternionLeftHom (value n q)) x : Metric.sphere (0 : E4) 1)) =
      (value n q : QH) * s3Quat x :=
    quaternionLeftHom_apply (value n q) (x : E4)
  change realProjectivePlaneQuotientMap
      (hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient
          (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient
            (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
              (quaternionLeftHom (value n q)) x))))).down =
    realProjectivePlaneQuotientMap
      (hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient
          (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) rotateAmbient x)))).down
  apply realProjectivePlaneQuotientMap_eq_iff.mpr
  rcases hbase with hbase | hbase
  · left
    apply Subtype.ext
    rw [rotatedHopfVector, rotatedHopfVector, hact]
    exact hbase
  · right
    rw [rotatedHopfVector, rotatedHopfVector, hact]
    exact hbase

end DifferentialGeometry.Geometry.QuaternionPrismHopfInvariance
