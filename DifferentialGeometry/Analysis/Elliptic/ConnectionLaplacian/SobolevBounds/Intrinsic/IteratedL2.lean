module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Intrinsic.L2

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open MeasureTheory
open scoped Manifold Topology Bundle ContDiff BigOperators ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem rawTensorConnLapIter_intrinsicL2_le_tensorPouSobolevNorm_sq_one
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (T : SmoothCcTensor g r s),
        ∫⁻ b, ENNReal.ofReal
            (riemannianFiberNormSq (I := I) (M := M) g r s b
              ((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g r s 1 T).toSection b))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
        C * (tensorPouSobolevNorm (I := I) (M := M) g 1 T) ^ 2 := by
  classical
  obtain ⟨C, hC_ne_top, hbound⟩ :=
    rawTensorConnLap_intrinsicL2_le_tensorPouSobolevNorm_sq (I := I) (M := M) g r s
  refine ⟨C, hC_ne_top, ?_⟩
  intro T
  have h_iter_section : ∀ x : M,
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g r s 1 T).toSection x =
        rawTensorConnLap (I := I) g r s (fun z : M => T.toSection z) x := by
    intro x
    rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_one]
    exact DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth_toSection_apply (I := I) g r s T x
  rw [lintegral_congr fun b => by rw [h_iter_section b]]
  exact hbound T

end Elliptic
end Analysis
end DifferentialGeometry

end
