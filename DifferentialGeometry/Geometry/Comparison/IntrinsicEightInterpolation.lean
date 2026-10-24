import DifferentialGeometry.Analysis.ODE.HyperbolicMidpoint
import DifferentialGeometry.Geometry.Comparison.IntrinsicEightMidpoint
import DifferentialGeometry.Geometry.Comparison.ExpandedIntrinsicEightInterpolation

set_option autoImplicit false

open Set Metric Real Topology
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem hyperbolicInterpolate_le_of_intrinsic_8_buffer
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (o : X) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    [LocallyCompactSpace (ball o (8 * R))]
    (hlocal : ∀ z : ball o (8 * R), ∃ Ω : Set (ball o (8 * R)),
      @IsOpen (ball o (8 * R))
        (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball o (8 * R))
        (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 8 * R)) κ Ω ∧ z ∈ Ω)
    {A : ℝ} (hA : 0 < A) (σ : Icc (0 : ℝ) A → X) (hσ : Isometry σ)
    (hσmem : ∀ s, σ s ∈ closedBall o (3 * R / 2)) {z : X} (hz : z ∈ closedBall o R)
    (hzero : dist z (σ ⟨0, ⟨le_rfl, hA.le⟩⟩) ≤ 2 * R)
    (hend : dist z (σ ⟨A, ⟨hA.le, le_rfl⟩⟩) ≤ 2 * R) :
    ∀ t ∈ Icc (0 : ℝ) A,
      hyperbolicInterpolate (sqrt κ) A
        (cosh (sqrt κ * dist z (σ ⟨0, ⟨le_rfl, hA.le⟩⟩)))
        (cosh (sqrt κ * dist z (σ ⟨A, ⟨hA.le, le_rfl⟩⟩))) t ≤
        cosh (sqrt κ * dist z (IccExtend hA.le σ t)) := by
  exact hyperbolicInterpolate_le_of_expanded_intrinsic_8_buffer
    hcurves o hκ hR hlocal hA σ hσ hσmem
    (closedBall_subset_closedBall (by linarith) hz)
    (by linarith) (by linarith)

end DifferentialGeometry.Geometry.Comparison.Toponogov
