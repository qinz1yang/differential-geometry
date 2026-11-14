module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.Handle.ClosedCellBall

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

local instance instChartedSpaceBallDiffeomorph (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (DifferentialGeometry.Topology.ClosedCell (m + 1)) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc m

private local instance (m : ℕ) :
    IsManifold (𝓡∂ (m + 1)) (⊤ : ℕ∞) (DifferentialGeometry.Topology.ClosedCell (m + 1)) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold m

namespace SmoothCutCapTransition

variable {P Q D N : OrientedThreeStage}

noncomputable def closedCellBallDiffeomorph (X : SmoothCutCapTransition P Q D N) :
    letI : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
    DifferentialGeometry.Topology.ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ Manifold.ThreeBall := by
  letI : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
  letI : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
  exact DifferentialGeometry.Topology.Handle.closedCellDiffeomorphClosedBall 2 X.ball_induced

theorem cap_isSmoothEmbedding_closedCell (X : SmoothCutCapTransition P Q D N)
    (b : X.trace.tubes.Boundary) :
    letI : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
    IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
      (fun z : DifferentialGeometry.Topology.ClosedCell 3 =>
        X.trace.capping.cap b (X.closedCellBallDiffeomorph z)) := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
  exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_diffeomorph_precomp
    (I := 𝓡∂ 3) (J := ThreeModel) (M := Manifold.ThreeBall) (N := N.Carrier)
    (P := DifferentialGeometry.Topology.ClosedCell 3)
    (X.trace.capping.cap b) (X.cap_smooth b) (X.closedCellBallDiffeomorph)

theorem closedCellBallDiffeomorph_sphereToClosedCell (X : SmoothCutCapTransition P Q D N)
    (z : Sphere 2) :
    letI : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
    letI : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
    X.closedCellBallDiffeomorph (DifferentialGeometry.Topology.sphereToClosedCell z) =
      Manifold.sphereToThreeBall z := by
  let thisBall : ChartedSpace (EuclideanHalfSpace 3) Manifold.ThreeBall := X.ballCharts
  let thisSmooth : IsManifold (𝓡∂ 3) ∞ Manifold.ThreeBall := X.ballSmooth
  apply Subtype.ext
  exact DifferentialGeometry.Topology.Handle.closedCellDiffeomorphClosedBall_apply 2 X.ball_induced
    (DifferentialGeometry.Topology.sphereToClosedCell z)

end SmoothCutCapTransition

end DifferentialGeometry.RicciFlow.Surgery.Topology
