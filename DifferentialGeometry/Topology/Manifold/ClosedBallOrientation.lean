module

public import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
public import DifferentialGeometry.Topology.Manifold.ScaledClosedBall
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.Manifold
abbrev ClosedBallOrientation.Ball (L : ℝ) := {x : (EuclideanSpace ℝ (Fin 3)) // ‖x‖ ≤ L}

theorem closedBall_inclusion_mfderiv_bijective {L : ℝ} (hL : 0 < L) (x : ClosedBallOrientation.Ball L) :
    letI := closedBallChartedSpace hL
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ClosedBallOrientation.Ball L → (EuclideanSpace ℝ (Fin 3))) x) := by
  let := closedBallChartedSpace hL
  exact bijective_mfderiv_of_isImmersionAt (𝓡∂ 3) (𝓡 3) _ x
    ((isSmoothEmbedding_closedBall_inclusion hL).isImmersion.isImmersionAt x) rfl

def closedBallSmoothOrientation {L : ℝ} (hL : 0 < L)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    SmoothOrientation (𝓡∂ 3) (ClosedBallOrientation.Ball L) := by
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  exact pullbackSmoothOrientation (𝓡∂ 3) (𝓡 3) (Subtype.val : ClosedBallOrientation.Ball L → (EuclideanSpace ℝ (Fin 3)))
    (isSmoothEmbedding_closedBall_inclusion hL).contMDiff
    (closedBall_inclusion_mfderiv_bijective hL) (euclideanSmoothOrientation (EuclideanSpace ℝ (Fin 3)) o)

theorem closedBallSmoothOrientation_pushforward {L : ℝ} (hL : 0 < L)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) (x : ClosedBallOrientation.Ball L) :
    letI := closedBallChartedSpace hL
    letI := closedBall_isManifold hL
    tangentOrientationEquiv (differentialEquivOfBijective (𝓡∂ 3) (𝓡 3)
      (Subtype.val : ClosedBallOrientation.Ball L → (EuclideanSpace ℝ (Fin 3))) (closedBall_inclusion_mfderiv_bijective hL) x).toLinearEquiv
        ((closedBallSmoothOrientation hL o).val x) = o := by
  let := closedBallChartedSpace hL
  let := closedBall_isManifold hL
  exact pullbackSmoothOrientation_pushforward (𝓡∂ 3) (𝓡 3) (Subtype.val : ClosedBallOrientation.Ball L → (EuclideanSpace ℝ (Fin 3)))
    (isSmoothEmbedding_closedBall_inclusion hL).contMDiff
    (closedBall_inclusion_mfderiv_bijective hL) (euclideanSmoothOrientation (EuclideanSpace ℝ (Fin 3)) o) x
end DifferentialGeometry.Topology.Manifold
