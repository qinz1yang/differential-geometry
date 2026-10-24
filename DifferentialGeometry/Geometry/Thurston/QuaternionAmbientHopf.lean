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
import DifferentialGeometry.Topology.Manifold.Quotient
import DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction
import DifferentialGeometry.Topology.ProjectiveSpace.Real
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.HopfSphere
import DifferentialGeometry.Topology.ThreeManifold.StandardFactors
import DifferentialGeometry.Topology.ThreeManifold.StandardSphere

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.QuaternionProjective
open scoped Manifold ContDiff

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace DifferentialGeometry.Geometry.QuaternionAmbientHopf

def quaternionHopfBase (z : Quaternion ℝ) : E3 :=
  !₂[(z * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis *
      star z).imI,
    -(z * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis *
      star z).imJ,
    (z * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis *
      star z).imK]

theorem ambientHopf_s3Quat (z : Quaternion ℝ) :
    DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf (s3Quat.symm z) =
      quaternionHopfBase z := by
  change DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf
      (!₂[z.re, -z.imK, z.imJ, -z.imI]) = quaternionHopfBase z
  ext i
  fin_cases i <;>
    simp [DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf,
      quaternionHopfBase,
      DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis] <;> ring

theorem quaternionHopfBase_right_normalizer (z r : Quaternion ℝ)
    (h : r * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis * star r =
          DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis ∨
      r * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis * star r =
          -DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis) :
    quaternionHopfBase (z * r) = quaternionHopfBase z ∨
      quaternionHopfBase (z * r) = -quaternionHopfBase z := by
  have hfactor :
      (z * r) * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis *
          star (z * r) =
        z * (r * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis *
          star r) * star z := by
    rw [star_mul]
    noncomm_ring
  rcases h with h | h
  · left
    unfold quaternionHopfBase
    rw [hfactor, h]
  · right
    unfold quaternionHopfBase
    rw [hfactor, h]
    ext i
    fin_cases i <;> simp

theorem quaternionEightAmbientHopf_invariant_or_neg (q : QuaternionGroup 2)
    (x : E4) :
    DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf
        (DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient
          ((quaternionEightSpaceFormEquiv q).val x)) =
        DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf
          (DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient x) ∨
      DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf
        (DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient
          ((quaternionEightSpaceFormEquiv q).val x)) =
        -DifferentialGeometry.Geometry.QuaternionProjective.ambientHopf
          (DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient x) := by
  let qh : Quaternion ℝ := quaternionEightHom q
  let z : Quaternion ℝ := star (s3Quat x)
  let r : Quaternion ℝ := star qh
  have hγ : (quaternionEightSpaceFormEquiv q).val =
      quaternionLeftHom (quaternionEightHom q) := rfl
  have hconj :
      s3Quat (DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient
        ((quaternionEightSpaceFormEquiv q).val x)) =
      star (s3Quat x) * star (quaternionEightHom q : Quaternion ℝ) := by
    rw [DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient_quaternion,
      hγ, quaternionLeftHom_apply, star_mul]
  have hpoint :
      DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient
          ((quaternionEightSpaceFormEquiv q).val x) =
        s3Quat.symm
          (star (s3Quat x) * star (quaternionEightHom q : Quaternion ℝ)) := by
    apply s3Quat.injective
    rw [s3Quat.apply_symm_apply]
    exact hconj
  have hx : DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient x =
      s3Quat.symm (star (s3Quat x)) := by
    apply s3Quat.injective
    rw [s3Quat.apply_symm_apply]
    exact DifferentialGeometry.Geometry.QuaternionProjective.conjugateAmbient_quaternion x
  have haxis :=
    DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHom_star_normalizes_hopf_axis q
  have hnorm :
      r * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis * star r =
          DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis ∨
        r * DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis * star r =
          -DifferentialGeometry.Geometry.QuaternionProjective.quaternionEightHopfAxis := by
    simpa [r, qh] using haxis
  rw [hpoint, hx, ambientHopf_s3Quat, ambientHopf_s3Quat]
  simpa [z, r, qh] using quaternionHopfBase_right_normalizer z r hnorm

theorem quaternionEightProjectedHopf_invariant (q : QuaternionGroup 2)
    (x : Metric.sphere (0 : E4) 1) :
    projectedHopf
      (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
        (quaternionEightSpaceFormEquiv q).val x) = projectedHopf x := by
  have hpoly := quaternionEightAmbientHopf_invariant_or_neg q (x : E4)
  change realProjectivePlaneQuotientMap
      (hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient
          (DifferentialGeometry.Geometry.sphereDiffeo (n := 3)
            (quaternionEightSpaceFormEquiv q).val x)))).down =
    realProjectivePlaneQuotientMap
      (hopfMap (standardThreeSphereLiftDiffeomorph.{0}
        (DifferentialGeometry.Geometry.sphereDiffeo (n := 3) conjugateAmbient x))).down
  apply realProjectivePlaneQuotientMap_eq_iff.mpr
  rcases hpoly with h | h
  · left
    apply Subtype.ext
    rw [hopfMap_lift_ambient, hopfMap_lift_ambient]
    simpa only [DifferentialGeometry.Geometry.sphereDiffeo_coe] using h
  · right
    rw [hopfMap_lift_ambient, hopfMap_lift_ambient]
    simpa only [DifferentialGeometry.Geometry.sphereDiffeo_coe] using h

noncomputable def quaternionEightProjectedHopf :
    quaternionEightSpaceForm.Orbit → RealProjectivePlane :=
  Quotient.lift projectedHopf (by
    intro x y hxy
    have hprojection : quaternionEightSpaceForm.projection x =
        quaternionEightSpaceForm.projection y := Quotient.sound hxy
    obtain ⟨γ, hγ⟩ :=
      (quaternionEightSpaceForm.projection_eq_iff x y).mp hprojection
    obtain ⟨q, hq⟩ := quaternionEightSpaceFormEquiv.surjective γ
    rw [← hγ, ← hq]
    exact (quaternionEightProjectedHopf_invariant q x).symm)

theorem quaternionEightProjectedHopf_projection
    (x : Metric.sphere (0 : E4) 1) :
    quaternionEightProjectedHopf (quaternionEightSpaceForm.projection x) =
      projectedHopf x := rfl

theorem quaternionEightProjectedHopf_smooth :
    ContMDiff (𝓡 3) (𝓡 2) ∞ quaternionEightProjectedHopf := by
  apply IsLocalDiffeomorph.contMDiff_of_comp_of_surjective
    quaternionEightSpaceForm.projection_isLocalDiffeomorph
    quaternionEightSpaceForm.projection_surjective
    ?_
  have hfactor :
      quaternionEightProjectedHopf ∘ quaternionEightSpaceForm.projection =
        projectedHopf := by
    funext x
    exact quaternionEightProjectedHopf_projection x
  rw [hfactor]
  exact projectedHopf_smooth

theorem quaternionEightProjectedHopf_surjective :
    Function.Surjective quaternionEightProjectedHopf := by
  intro y
  obtain ⟨x, hx⟩ := projectedHopf_surjective y
  exact ⟨quaternionEightSpaceForm.projection x,
    (quaternionEightProjectedHopf_projection x).trans hx⟩

end DifferentialGeometry.Geometry.QuaternionAmbientHopf
