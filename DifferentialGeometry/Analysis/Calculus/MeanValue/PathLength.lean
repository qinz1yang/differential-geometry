module

public import DifferentialGeometry.Geometry.Comparison.MeanValue
import DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

noncomputable section

open Set Bundle Manifold
open scoped Manifold ENNReal ContDiff

namespace DifferentialGeometry.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem abs_sub_le_mul_pathELength (h : SmoothRiemannianMetric I M) {f : M → ℝ}
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t)) {L : ℝ} (hL : 0 < L)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
      |mvfderiv I f (γ t) v| ≤ L * Real.sqrt (h.inner (γ t) v v)) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨h.toRiemannianMetric⟩
    ENNReal.ofReal |f (γ 1) - f (γ 0)| ≤ ENNReal.ofReal L * pathELength I γ 0 1 := by
  exact DifferentialGeometry.Geometry.Comparison.ofReal_abs_sub_le_mul_pathELength
    (I := I) h hγ hf hL hbound

end DifferentialGeometry.Analysis
