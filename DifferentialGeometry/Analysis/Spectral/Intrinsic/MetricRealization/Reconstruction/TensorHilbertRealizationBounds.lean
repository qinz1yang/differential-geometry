module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.SobolevNonlinearity.DenseCore
public import DifferentialGeometry.Analysis.Calculus.HomogeneousBounds

public section

section

open Bundle Manifold Set Filter ContinuousLinearMap
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction




section LeRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

omit [BoundarylessManifold I M] in
theorem metricCauchySchwarzBound_of_le_radius
    (g₀ : SmoothRiemannianMetric I M) {δ R Q : ℝ} (hRQ : R ≤ Q)
    (hrealQ : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) T‖ ≤ Q →
        DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ) :
    ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ :=
  fun T hT => hrealQ T (hT.trans hRQ)

end LeRadius

section BallRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem exists_gFibreOpBound_const_of_ball_realization
    (g₀ : SmoothRiemannianMetric I M) {δ P : ℝ}
    (hP : 0 < P) (hδ : δ ≤ 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
          (((1 : ℕ) : ℝ) + 1) T‖ ≤ P →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ T : SmoothCcTensor g₀ 0 2,
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T)
          (C * ‖smoothCcToTensorHs (I := I) (M := M) g₀
            (((1 : ℕ) : ℝ) + 1) T‖)) ∧
      P / 4 ≤ 1 / (2 * C) := by
  let ν : SmoothCcTensor g₀ 0 2 → ℝ := fun T =>
    ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) T‖
  let B : SmoothCcTensor g₀ 0 2 → (x : M) →
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun T => TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T
  have hν_nonneg : ∀ T : SmoothCcTensor g₀ 0 2, 0 ≤ ν T := fun T => norm_nonneg _
  have hν_pos : ∀ T : SmoothCcTensor g₀ 0 2, T ≠ 0 → 0 < ν T := by
    intro T hT
    have hne : smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T ≠ 0 := by
      intro h
      apply hT
      apply smoothHs_inj (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1)
      rw [h, smoothCcToTensorHs_zero]
    exact norm_pos_iff.mpr hne
  have hν_smul : ∀ (c : ℝ) (T : SmoothCcTensor g₀ 0 2), ν (c • T) = |c| * ν T := by
    intro c T
    calc
      ν (c • T) = ‖smoothCcToTensorHs (I := I) (M := M) g₀
          (((1 : ℕ) : ℝ) + 1) (c • T)‖ := rfl
      _ = ‖c • smoothCcToTensorHs (I := I) (M := M) g₀
          (((1 : ℕ) : ℝ) + 1) T‖ := by
        rw [smoothCcToTensorHs_smul]
      _ = |c| * ν T := by
        rw [tensorHs_norm_smul]
  have hB : ∀ (c : ℝ) (T : SmoothCcTensor g₀ 0 2) (x : M)
      (v w : TangentSpace I x), B (c • T) x v w = c * B T x v w := by
    intro c T x v w
    simpa only [B] using ccTensorBilinSymm_smul (I := I) g₀ c T x v w
  have hball : ∀ T : SmoothCcTensor g₀ 0 2, ν T ≤ P →
      DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (B T) δ := by
    intro T hT
    exact hreal T hT
  obtain ⟨C, hC, hbound, hrecip⟩ :=
    DifferentialGeometry.Analysis.exists_linear_bound_of_ball_bound
      (V := SmoothCcTensor g₀ 0 2) (ν := ν) hν_nonneg hν_pos hν_smul g₀
      (B := B) hB hP hδ hball
  exact ⟨C, hC, hbound, hrecip⟩

end BallRealization




end DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

end
