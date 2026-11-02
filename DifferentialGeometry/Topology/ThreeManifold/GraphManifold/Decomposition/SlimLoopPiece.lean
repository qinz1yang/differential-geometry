import Mathlib
import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Smooth
import DifferentialGeometry.Analysis.Elliptic.MetricDensity
import DifferentialGeometry.Analysis.Elliptic.MetricExtension.ClosedCellDensity
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.EffectiveSourceRegularity
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.LeibnizCoefficients
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ClassicalEquation
import DifferentialGeometry.Analysis.Sobolev.Chart.Regularity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialSource
import DifferentialGeometry.Analysis.Sobolev.Solutions.SobolevToCinftyRep
import DifferentialGeometry.Analysis.Spectral.CurvatureOperatorSpectrum
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.SmoothStrongPair
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.StrongSpectral
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.GalerkinPairing
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.SmallC0
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Separable
import DifferentialGeometry.Geometry.Bundle.LocalFramePullback
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.CenteredJetBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Compact
import DifferentialGeometry.Geometry.Comparison.Distance.LocalSegmentSmoothness
import DifferentialGeometry.Geometry.Connection.Laplacian.PullbackHom
import DifferentialGeometry.Geometry.Connection.ModelNorm
import DifferentialGeometry.Geometry.Curvature.UniversalCover
import DifferentialGeometry.Analysis.Calculus.CalculusBackground
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ChartConvergence
import DifferentialGeometry.Geometry.Neck.SpatialNeckBusemannDiameter
import DifferentialGeometry.Geometry.Metric.EndChart
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Order.Interval.Set.IsoIoo
import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassReduction
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegment
import DifferentialGeometry.Geometry.Geodesic.Minimizing.TriangleEquality
import DifferentialGeometry.Geometry.Measure.Area.WeakBoundaryCompetitors
import DifferentialGeometry.Geometry.Metric.Comparison.PathLength
import DifferentialGeometry.Geometry.Metric.Conformal.Connection
import DifferentialGeometry.Geometry.Metric.Conformal.Operators
import DifferentialGeometry.Geometry.Metric.Sphere.TwoDimensionalQuotient
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.FirstVariation
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.ConductivityStream
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.RegularizedMetric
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
import DifferentialGeometry.Topology.PiecewiseLinear.CollaredSheetAnnuliEnlargement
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
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Seams
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SublevelPieces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SublevelPiecesApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.EmbeddedPieces
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Transport
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreAmbientSmooth
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapNeckManifold
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCutCapGeometry
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FullRetainedUnchangedLocus
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Lift

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {W : CompactCarrier.{0}} (O : Set W.Carrier)

open Classical in
def clopenFn (x : W.Carrier) : ℝ :=
  if x ∈ O then -1 else 1

theorem clopenFn_of_mem {x : W.Carrier} (hx : x ∈ O) : clopenFn O x = -1 :=
  by simp [clopenFn, hx]

theorem clopenFn_of_not_mem {x : W.Carrier} (hx : x ∉ O) : clopenFn O x = 1 :=
  by simp [clopenFn, hx]

theorem clopenFn_le_zero_iff {O : Set W.Carrier} {x : W.Carrier} :
    clopenFn O x ≤ 0 ↔ x ∈ O := by
  by_cases hx : x ∈ O
  · rw [clopenFn_of_mem O hx]
    exact iff_of_true (by norm_num) hx
  · rw [clopenFn_of_not_mem O hx]
    exact iff_of_false (by norm_num) hx

variable {O}

theorem clopenFn_smooth (hO : IsClopen O) : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (clopenFn O) := by
  intro x
  by_cases hx : x ∈ O
  · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hO.isOpen.mem_nhds hx] with y hy
    exact clopenFn_of_mem O hy
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hO.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact clopenFn_of_not_mem O hy

theorem clopenFn_ne_zero (x : W.Carrier) : clopenFn O x ≠ 0 := by
  by_cases hx : x ∈ O
  · rw [clopenFn_of_mem O hx]
    norm_num
  · rw [clopenFn_of_not_mem O hx]
    norm_num

theorem clopenFn_reg (x : W.Carrier) (hx : clopenFn O x = 0) :
    mfderiv W.model 𝓘(ℝ, ℝ) (clopenFn O) x ≠ 0 :=
  (clopenFn_ne_zero x hx).elim

theorem clopenFn_int (x : W.Carrier) (hx : clopenFn O x = 0) : x ∈ W.interior :=
  (clopenFn_ne_zero x hx).elim

def clopenIdx {x₀ : W.Carrier} (hx₀ : x₀ ∈ O) :
    ConnectedComponents {x : W.Carrier // clopenFn O x ≤ 0} :=
  ConnectedComponents.mk ⟨x₀, (clopenFn_le_zero_iff).2 hx₀⟩

def clopenPiece (hO : IsClopen O) {x₀ : W.Carrier} (hx₀ : x₀ ∈ O) : PieceEmbedding W :=
  carrierSublevelPiece W (clopenFn O) 0 (clopenFn_smooth hO) clopenFn_reg clopenFn_int
    (clopenIdx hx₀)

theorem range_clopenPiece (hO : IsClopen O) (hc : IsPreconnected O) {x₀ : W.Carrier}
    (hx₀ : x₀ ∈ O) : range (clopenPiece hO hx₀).map = O := by
  rw [clopenPiece, range_carrierSublevelPiece]
  have hmem : x₀ ∈ {x : W.Carrier | clopenFn O x ≤ 0} := (clopenFn_le_zero_iff).2 hx₀
  have h1 := connectedComponentIn_eq_image hmem
  have h2 : connectedComponentIn {x : W.Carrier | clopenFn O x ≤ 0} x₀ = O := by
    have hset : {x : W.Carrier | clopenFn O x ≤ 0} = O :=
      Set.ext fun x => clopenFn_le_zero_iff
    have key : ∀ S : Set W.Carrier, S = O → x₀ ∈ S → connectedComponentIn S x₀ = O := by
      rintro S rfl hxS
      exact hc.connectedComponentIn hxS
    exact key _ hset hmem
  have h3 : ConnectedComponents.mk ⁻¹' {clopenIdx hx₀} =
      connectedComponent (⟨x₀, hmem⟩ : {x : W.Carrier // clopenFn O x ≤ 0}) :=
    connectedComponents_preimage_singleton
  rw [h3]
  exact h1.symm.trans h2

theorem map_mem_clopenPiece (hO : IsClopen O) {x₀ : W.Carrier} (hx₀ : x₀ ∈ O)
    (q : (clopenPiece hO hx₀).Piece) : (clopenPiece hO hx₀).map q ∈ O :=
  (clopenFn_le_zero_iff).1 q.1.2

theorem clopenPiece_localDiffeo (hO : IsClopen O) {x₀ : W.Carrier} (hx₀ : x₀ ∈ O)
    (q : (clopenPiece hO hx₀).Piece) :
    IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ (clopenPiece hO hx₀).map q :=
  carrierSublevelPiece_isLocalDiffeomorphAt W (clopenFn O) 0 (clopenFn_smooth hO)
    clopenFn_reg clopenFn_int (clopenIdx hx₀) q (by
      have h := clopenFn_of_mem O (map_mem_clopenPiece hO hx₀ q)
      change clopenFn O ((clopenPiece hO hx₀).map q) < 0
      rw [h]
      norm_num)

theorem clopenPiece_boundary_empty (hO : IsClopen O) (hint : O ⊆ W.interior)
    {x₀ : W.Carrier} (hx₀ : x₀ ∈ O) :
    (𝓡∂ 3).boundary (clopenPiece hO hx₀).Piece = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  rcases (carrierSublevelPiece_isBoundaryPoint_iff (i := clopenIdx hx₀)).1 hq with hb | hz
  · exact ((W.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
      (hint (map_mem_clopenPiece hO hx₀ q))) hb
  · exact clopenFn_ne_zero _ hz

theorem contMDiff_of_comp_localDiffeo {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] (P : PieceEmbedding W) {g : N → P.Piece} (hg : Continuous g)
    (hP : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ P.map q)
    (hgs : ContMDiff J W.model ∞ (P.map ∘ g)) : ContMDiff J (𝓡∂ 3) ∞ g :=
  DifferentialGeometry.contMDiff_of_continuous_of_comp_isLocalDiffeomorph
    (f := P.map) (g := g) hP hg hgs

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
