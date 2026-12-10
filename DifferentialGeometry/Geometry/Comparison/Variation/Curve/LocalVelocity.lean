module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Variation.Curve




open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem velocity_rep_diffAt
    (gamma : ℝ → M) (t : ℝ)
    (hgamma : ContMDiffAt (modelWithCornersSelf ℝ ℝ) I ∞ gamma t) :
    DifferentiableAt ℝ
      (chartRepAt (I := I) gamma
        (fun s ↦ (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma s :
          ℝ →L[ℝ] TangentSpace I (gamma s)) (1 : ℝ)) t) t := by
  have hgamma2 : ContMDiffAt (modelWithCornersSelf ℝ ℝ) I 2 gamma t :=
    hgamma.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  change DifferentiableAt ℝ
    (fun u : ℝ =>
      ((trivializationAt E (TangentSpace I) (gamma t)).continuousLinearMapAt
        ℝ (gamma u)) (mfderiv 𝓘(ℝ, ℝ) I gamma u (1 : ℝ))) t
  exact Connection.ParallelTransport.Derivative.velocity_coord_diff (I := I) gamma t hgamma2




end DifferentialGeometry.Geometry.Comparison.Variation.Curve
