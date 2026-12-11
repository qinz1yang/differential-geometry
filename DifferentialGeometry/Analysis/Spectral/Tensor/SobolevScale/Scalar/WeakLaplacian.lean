module

public import DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.SpectralIdentification
public import Mathlib.Topology.DenseEmbedding
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.UniformMulAction

public section

noncomputable section
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

theorem tensorHs_coeff_eq_of_weak_laplacian
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (u : DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs g 0 0 σ)
    (f : DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.TensorHs g 0 0 τ)
    (hweak : ∀ T : DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor g 0 0,
      ⟪DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.toL2 T,
        (DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0) hτ f)⟫_ℝ =
      ⟪DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.toL2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 T),
        (DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0) hσ u)⟫_ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx g 0 0) :
    f.coeff i =
      -Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda i * u.coeff i := by
  have h := hweak
    (DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth g 0 0 i)
  rw [DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.rawTensorConnLap_scalarEigenvector_eq,
    real_inner_smul_left] at h
  rw [DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.toL2_apply,
    DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.eigenvectorSmooth_scalar_eq_basis,
    ← DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.tensorL2Coeff_eq_inner,
    ← DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.tensorL2Coeff_eq_inner,
    DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.tensorHsToL2_tensorL2Coeff,
    DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.tensorHsToL2_tensorL2Coeff] at h
  exact h

end DifferentialGeometry.Analysis.Spectral
