module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.TensorRS
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

noncomputable section

open DifferentialGeometry.Geometry.Connection

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Residual



open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Perturbation (gFibreOpBound)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev (ccTensorBilinSymm ccTensorBilin ccTensorBilinSymm_contMDiff ccTensorBilinSymm_apply ccTensorBilinSymm_symm)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction (ccTensorBilin_apply ccTensorModel)
open DifferentialGeometry.Geometry.TensorField.Mixed (ccTensorMultilinear)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]




omit [BoundarylessManifold I M] in
theorem iteratedCovGrad_gagliardoNirenberg_interpolation (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    {Cgn : ℕ → ℝ}
    (hCgn_ch : ∀ (k : ℕ) (hk : 1 ≤ k),
      (DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
        (I := I) (M := M) g₀ 0 (2 + 2) k hk).choose = Cgn k)
    {Lam : ℝ} (hLam_nn : 0 ≤ Lam)
    (hΛsup_v2 : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 2) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P).toSection x) ≤ Lam ^ 2)
    (i₀ : ℕ) (hi₀ : 1 ≤ i₀) (j : ℕ) (hj0 : 0 < j) (hji : j < i₀) :
    (∫ x, (riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((2 + 2) + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + 2) j
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P)).toSection x)) ^ ((i₀ : ℝ) / (j : ℝ))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ^ ((j : ℝ) / (i₀ : ℝ)) ≤
      Cgn i₀ * Lam ^ (2 * (1 - (j : ℝ) / (i₀ : ℝ))) *
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P)‖ ^ (2 * (j : ℝ) / (i₀ : ℝ)) := by
  have hGNspec := (DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.exists_gagliardoNirenberg_iteratedCovGrad_lpFiberNorm_le_rs
    (I := I) (M := M) g₀ 0 (2 + 2) i₀ hi₀).choose_spec.2
  have hb := hGNspec (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P) Lam hLam_nn hΛsup_v2 j hj0 hji
  rw [hCgn_ch i₀ hi₀] at hb
  have hnorm : Integration.L2.Pairing.tensorL2Norm (I := I) g₀ 0 ((2 + 2) + i₀)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P)).toFun =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀ (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P)‖ :=
    (SmoothCcTensor.norm_def (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 (2 + 2) i₀
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P))).symm
  rw [hnorm] at hb
  exact hb





end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Residual

end
