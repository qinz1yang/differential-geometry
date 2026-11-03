module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerLowerBound

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Metric
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section UpperBound

variable [NeZero (Module.finrank ℝ E)]
variable [T2Space M] [CompactSpace M] [I.Boundaryless]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartTensorInnerPointwise_rs_model_upper_bound_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ T : TensorRSModel r s ℝ E,
          chartTensorInnerPointwiseRsModel (I := I) (M := M)
            g r s α b T T ≤ C * ‖T‖ ^ 2 := by
  classical
  let K_M : Set M := tsupport (fun x : M =>
    ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
      : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
  have hK_M_compact : IsCompact K_M :=
    pouTsupport_isCompact (I := I) (M := M) α
  have hK_M_sub_baseSet :
      K_M ⊆ (trivializationAt E (TangentSpace I) α).baseSet :=
    pouTsupport_subset_baseSet (I := I) (M := M) α
  let Q : M → TensorRSModel r s ℝ E →ₗ[ℝ] TensorRSModel r s ℝ E →ₗ[ℝ] ℝ :=
    fun b => chartTensorInnerPointwiseRsModelForm (I := I) (M := M) g r s α b
  have hQ : ContinuousOn (fun p : M × TensorRSModel r s ℝ E => Q p.1 p.2 p.2)
      (K_M ×ˢ (Set.univ : Set (TensorRSModel r s ℝ E))) := by
    refine (chartTensorInnerPointwise_rs_model_quadratic_continuousOn
      (I := I) (M := M) g r s α).mono ?_
    intro p hp
    exact ⟨hK_M_sub_baseSet hp.1, Set.mem_univ _⟩
  have hpos : ∀ b ∈ K_M, ∀ T : TensorRSModel r s ℝ E, T ≠ 0 → 0 < Q b T T := by
    intro b hb T hT
    exact chartTensorInnerPointwise_rs_model_pos_of_ne_zero
      (I := I) (M := M) g r s α (hK_M_sub_baseSet hb) hT
  obtain ⟨_lam, C, _hlam, hC, hbounds⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_quadratic_form_bounds_of_compact
      (X := M) (V := TensorRSModel r s ℝ E) (K := K_M) hK_M_compact hQ hpos
  exact ⟨C, hC, fun b hb T => by simpa [Q] using (hbounds b hb T).2⟩


end UpperBound

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
