module

public import DifferentialGeometry.Geometry.Collapse.CutPieceBallsImage
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Analysis.Order.ENNRealTruncatedSup
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime.LateCutFamily

universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
  {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem cutPiece_ball_tests (L : LateCutFamily F K slices) (j : ℕ)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (i : Fin (L.decomposition j C).components.count)
    (p : ((L.decomposition j C).component i).Carrier) {r : ℝ}
    (hd : ENNReal.ofReal r <
      distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p) :
    cutPieceMap (L.decomposition j C) i '' riemannianBallOf (L.metric j C i) p r =
        riemannianBallOf ((slices j).componentMetric C) (cutPieceMap (L.decomposition j C) i p) r ∧
      (ENNReal.ofReal r < CurvatureRadius.curvatureRadius (L.metric j C i) p ↔
        ENNReal.ofReal r <
          CurvatureRadius.curvatureRadius ((slices j).componentMetric C) (cutPieceMap (L.decomposition j C) i p)) ∧
      DifferentialGeometry.Geometry.Measure.ballVolume (L.metric j C i) p r =
        DifferentialGeometry.Geometry.Measure.ballVolume ((slices j).componentMetric C) (cutPieceMap (L.decomposition j C) i p) r ∧
      ∀ k : ℕ, ∀ q ∈ riemannianBallOf (L.metric j C i) p r,
        curvatureDerivativeNorm (L.metric j C i) k q =
          curvatureDerivativeNorm ((slices j).componentMetric C) k
            (cutPieceMap (L.decomposition j C) i q) :=
  ⟨image_cutPieceMap_riemannianBallOf _ _ i _ (L.induced j C i) hd.le,
    ofReal_lt_curvatureRadius_cutPieceMap_iff _ _ (L.induced j C i) hd,
    ballVolume_cutPieceMap_of_le _ _ i _ (L.induced j C i) hd.le,
    fun k _ hq => curvatureDerivativeNorm_cutPieceMap_of_mem_ball _ _ i _ (L.induced j C i) k hd.le hq⟩

theorem cutPiece_curvatureDerivativeNorm_le_of_ambient (L : LateCutFamily F K slices) (j : ℕ)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (i : Fin (L.decomposition j C).components.count)
    (p : ((L.decomposition j C).component i).Carrier) {r : ℝ}
    (hd : ENNReal.ofReal r ≤
      distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p)
    (k : ℕ) {B : ℝ}
    (hamb : ∀ y ∈ riemannianBallOf ((slices j).componentMetric C)
        (cutPieceMap (L.decomposition j C) i p) r,
      curvatureDerivativeNorm ((slices j).componentMetric C) k y ≤ B) :
    ∀ q ∈ riemannianBallOf (L.metric j C i) p r, curvatureDerivativeNorm (L.metric j C i) k q ≤ B := by
  intro q hq
  rw [curvatureDerivativeNorm_cutPieceMap_of_mem_ball _ _ i _ (L.induced j C i) k hd hq]
  apply hamb
  rw [← image_cutPieceMap_riemannianBallOf _ _ i _ (L.induced j C i) hd]
  exact mem_image_of_mem _ hq

theorem cutPiece_curvatureRadius_eq_of_lt (L : LateCutFamily F K slices) (j : ℕ)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (i : Fin (L.decomposition j C).components.count)
    (p : ((L.decomposition j C).component i).Carrier)
    (hlt : CurvatureRadius.curvatureRadius (L.metric j C i) p <
      distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p) :
    CurvatureRadius.curvatureRadius ((slices j).componentMetric C) (cutPieceMap (L.decomposition j C) i p) =
      CurvatureRadius.curvatureRadius (L.metric j C i) p :=
  curvatureRadius_cutPieceMap_eq_of_lt _ _ i _ (L.induced j C i) hlt

end DifferentialGeometry.RicciFlow.LongTime.LateCutFamily
