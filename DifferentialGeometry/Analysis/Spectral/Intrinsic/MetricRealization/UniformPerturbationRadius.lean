module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2PointwiseUniform
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section

set_option autoImplicit false

section

open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace
open Bundle Manifold MeasureTheory Set Filter
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem exists_uniform_metricPerturbationRadius_of_curvatureAction
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ Cpt K : ℝ}
    (hCpt : 0 ≤ Cpt)
    (hact : ∀ g : SmoothRiemannianMetric I M,
      MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
      (∀ a ≤ 3, MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
      IsCurvAction0 (I := I) (M := M) g 2 K)
    (hmorrey : ∀ g : SmoothRiemannianMetric I M,
      MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
      (∀ a ≤ 3, MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
      ∀ (T : SmoothCcTensor g 0 2) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x (T.toSection x) ≤
          Cpt ^ 2 * ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ g : SmoothRiemannianMetric I M,
      MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
      (∀ a ≤ 3, MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
      ∀ T : SmoothCcTensor g 0 2,
        ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1) T‖ ≤ ρ →
          gFibreOpBound (I := I) (M := M) g (Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) (1 / 3) := by
  refine ⟨actionRealizationRadius Cpt K (Module.finrank ℝ E),
    actionRealizationRadius_pos hCpt K (Module.finrank ℝ E), ?_⟩
  intro g hEq hjet T hT
  have hsmall := realize_at_action (I := I) (M := M) hDim g
    (hact g hEq hjet) hCpt (hmorrey g hEq hjet) T hT
  exact metricCauchySchwarzBound_mono (I := I) (M := M) g
    (Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T)
    (de_turck_remainder_contraction_threshold_le_third_of_ne_zero
      (Module.finrank ℝ E)) hsmall

end DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization

end
