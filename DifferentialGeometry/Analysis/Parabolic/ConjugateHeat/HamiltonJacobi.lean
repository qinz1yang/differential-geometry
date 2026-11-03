module

public import DifferentialGeometry.Geometry.Operator.Family.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem bracket_eq_zero_of_hamilton_jacobi
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    {V f R : ℝ → M → ℝ} {s : ℝ} (x : M) (hs : 0 < s)
    (hVR : V s x = -R s x)
    (hheat : HasDerivAt (fun r => f r x)
      (laplacianAt (I := I) G s (f s) x -
        (G.metric s).inner x (gradientFun (G.metric s) (f s) x)
          (gradientFun (G.metric s) (f s) x) - V s x -
        (Module.finrank ℝ E : ℝ) / (2 * s)) s)
    (hHJ : 2 * deriv (fun r => f r x) s +
      (G.metric s).inner x (gradientFun (G.metric s) (f s) x)
        (gradientFun (G.metric s) (f s) x) - R s x + f s x / s = 0) :
    s * (2 * laplacianAt (I := I) G s (f s) x -
      (G.metric s).inner x (gradientFun (G.metric s) (f s) x)
        (gradientFun (G.metric s) (f s) x) + R s x) + f s x -
      (Module.finrank ℝ E : ℝ) = 0 := by
  rw [hVR] at hheat
  simp only [sub_eq_add_neg, neg_neg, add_assoc] at hheat
  rw [hheat.deriv] at hHJ
  field_simp [ne_of_gt hs] at hHJ ⊢
  nlinarith

end DifferentialGeometry.Analysis.Parabolic
