module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.EndomorphismTermAlgebra

public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Calculus.MetricPerturbation

open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem convexPerturbation_jetBounds (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (T T' : SmoothCcTensor g₀ 0 2) {δ δ' R : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (hT : ∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R)
    (hT' : ∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    metricCauchySchwarzBound (I := I) (M := M) g₀
        (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
        ((1 - s) * δ' + s * δ) ∧
      ∀ j : ℕ, j ≤ a + 2 →
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
  have h1 : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
  have h2 : (0 : ℝ) ≤ s := hs.1
  constructor
  · have hraw := convexPerturbation_gFibreOpBound_abs (I := I) (M := M) g₀ T T' hδ hδ' s
    simpa only [abs_of_nonneg h1, abs_of_nonneg h2] using hraw
  · intro j hj
    have heq : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s) =
        (1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T' +
          s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
    rw [heq]
    calc
      ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T' +
          s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤
          ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ +
            ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ +
            s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ (1 - s) * R + s * R := by
        gcongr
        · exact hT' j hj
        · exact hT j hj
      _ = R := by ring

end DifferentialGeometry.Analysis.Calculus.MetricPerturbation

end
