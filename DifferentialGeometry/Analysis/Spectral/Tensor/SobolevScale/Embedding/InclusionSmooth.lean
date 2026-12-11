module

public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion
public import DifferentialGeometry.Geometry.Metric.Basic

public section

noncomputable section

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem tensorHsInclusion_smoothCcToTensorHs (g₀ : SmoothRiemannianMetric I M)
    {τ σ : ℝ} (hτσ : τ ≤ σ) (T : SmoothCcTensor g₀ 0 2) :
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2) hτσ
        (smoothCcToTensorHs (I := I) (M := M) g₀ σ T) =
      smoothCcToTensorHs (I := I) (M := M) g₀ τ T := by
  refine Tensor.SobolevScale.TensorHs.ext ?_
  funext i
  rw [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, smoothCcToTensorHs_coeff, smoothCcToTensorHs_coeff]

end DifferentialGeometry.Analysis.Spectral

end
