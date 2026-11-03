module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2PointwiseUniform
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace
open Bundle Manifold MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local instance UniformMetricPerturbationRadius.instCompleteSpace_differentialGeometry : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem exists_uniform_metricPerturbationRadius_of_curvatureAction
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ Cpt K : ℝ}
    (_hΛ : 1 ≤ Λ) (hCpt : 0 ≤ Cpt)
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
            ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ g : SmoothRiemannianMetric I M,
      MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
      (∀ a ≤ 3, MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
      ∀ T : SmoothCcTensor g 0 2,
        ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1) T‖ ≤ ρ →
          gFibreOpBound (I := I) (M := M) g (ccTensorBilinSymm (I := I) g T) (1 / 3) := by
  refine ⟨actionRealizationRadius Cpt K (Module.finrank ℝ E),
    actionRealizationRadius_pos hCpt K (Module.finrank ℝ E), ?_⟩
  intro g hEq hjet T hT
  have hsmall := realize_at_action (I := I) (M := M) hDim g
    (hact g hEq hjet) hCpt (hmorrey g hEq hjet) T hT
  exact metricCauchySchwarzBound_mono (I := I) (M := M) g
    (ccTensorBilinSymm (I := I) g T)
    (de_turck_remainder_contraction_threshold_le_third_of_ne_zero
      (Module.finrank ℝ E)) hsmall

end DifferentialGeometry.Geometry.Metric

end
