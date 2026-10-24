import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.CovariantDerivative
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.Tensor
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.OperatorNorm
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.JinvContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.Defs
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerPointwiseUpperBound
import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.CovNormBound
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.ChartTwistBound
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.SlotBound
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivativeAgreement

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma tensorRepr_chart_pulled_component_contDiffAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb_chart : b ∈ (chartAt H α).source) :
    ContDiffAt ℝ 2
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx ∘
        (extChartAt I α).symm) (extChartAt I α b) :=
  tensorChartComponentRaw_chartPulled_contDiffAt
    (I := I) (M := M) g r s T α Idx Jdx 2 hb_chart

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma iteratedFDeriv_two_tensorRepr_opNorm_le_sum_iteratedFDeriv_components
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M) {b : M}
    (hb_chart : b ∈ (chartAt H α).source) :
    ‖iteratedFDeriv ℝ 2
        (tensorRSChartESectionRepr (I := I) r s α
            (fun y : M => T.toSection y) ∘ (extChartAt I α).symm)
        (extChartAt I α b)‖ ≤
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          ‖iteratedFDeriv ℝ 2
              (tensorChartComponentRaw (I := I) (M := M) g r s T α
                Idx Jdx ∘ (extChartAt I α).symm) (extChartAt I α b)‖ *
            ‖tensorChartBasisElement (E := E) r s Idx Jdx‖ := by
  classical
  let bvec : TensorCompIdx r s → TensorRSModel r s ℝ E :=
    fun p => tensorChartBasisElement (E := E) r s p.1 p.2
  let c : TensorCompIdx r s → E → ℝ :=
    fun p y => tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2
      ((extChartAt I α).symm y)
  have hrep : ∀ y : E,
      tensorRSChartESectionRepr (I := I) r s α
          (fun z : M => T.toSection z) ((extChartAt I α).symm y) =
        ∑ p, c p y • bvec p := by
    intro y
    rw [Fintype.sum_prod_type]
    change tensorRSChartESectionRepr (I := I) r s α
        (fun z : M => T.toSection z) ((extChartAt I α).symm y) =
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
              ((extChartAt I α).symm y) •
            tensorChartBasisElement (E := E) r s Idx Jdx
    exact tensorRSModel_eq_sum_basis (E := E) r s _
  have hc : ∀ p, ContDiffAt ℝ 2 (c p) (extChartAt I α b) :=
    fun p => tensorChartComponentRaw_chartPulled_contDiffAt
      (I := I) (M := M) g r s T α p.1 p.2 2 hb_chart
  have h := DifferentialGeometry.Analysis.Calculus.norm_iteratedFDeriv_le_sum_norm_iteratedFDeriv_of_eq_sum_smul
    (b := bvec)
    (f := fun y : E => tensorRSChartESectionRepr (I := I) r s α
      (fun z : M => T.toSection z) ((extChartAt I α).symm y))
    (c := c) (N := 2) (x := extChartAt I α b) hrep hc
  rw [Fintype.sum_prod_type] at h
  change ‖iteratedFDeriv ℝ 2
        (fun y : E =>
          tensorRSChartESectionRepr (I := I) r s α
            (fun z : M => T.toSection z) ((extChartAt I α).symm y))
        (extChartAt I α b)‖ ≤
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          ‖iteratedFDeriv ℝ 2
            (fun y : E =>
              tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                ((extChartAt I α).symm y))
            (extChartAt I α b)‖ *
            ‖tensorChartBasisElement (E := E) r s Idx Jdx‖
  simpa only [bvec, c] using h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem iteratedFDeriv_two_tensorRSChartE_section_repr_opNorm_le_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : SmoothCcTensor g r s) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {b : M}, b ∈ (chartAt H α).source →
        ‖iteratedFDeriv ℝ 2
          (tensorRSChartESectionRepr (I := I) r s α
              (fun y : M => T.toSection y) ∘ (extChartAt I α).symm)
          (extChartAt I α b)‖
        ≤ K * (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              ‖iteratedFDeriv ℝ 2
                (tensorChartComponentRaw (I := I) (M := M) g r s T α
                  Idx Jdx ∘ (extChartAt I α).symm) (extChartAt I α b)‖) := by
  classical
  set K_basis : ℝ := tensorChartBasisNormConstant (E := E) r s with hK_basis_def
  have hK_basis_nn : 0 ≤ K_basis :=
    tensorChartBasisNormConstant_nonneg (E := E) r s
  refine ⟨K_basis, hK_basis_nn, ?_⟩
  intro b hb_chart
  refine le_trans
    (iteratedFDeriv_two_tensorRepr_opNorm_le_sum_iteratedFDeriv_components
      (I := I) (M := M) g r s T α (b := b) hb_chart) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro Idx _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro Jdx _
  rw [mul_comm K_basis _]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact tensorChartBasisElement_norm_le (E := E) r s Idx Jdx

end Elliptic
end Analysis
end DifferentialGeometry

end
