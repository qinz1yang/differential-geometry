import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.CovariantDerivative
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

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorRepr_norm_le_sum_components
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M) (b : M) :
    ‖tensorRSChartESectionRepr (I := I) r s α
        (fun y : M => T.toSection y) b‖ ≤
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          |tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx b| *
            tensorChartBasisNormConstant (E := E) r s := by
  classical
  let bvec : TensorCompIdx r s → TensorRSModel r s ℝ E :=
    fun p => tensorChartBasisElement (E := E) r s p.1 p.2
  let c : TensorCompIdx r s → M → ℝ :=
    fun p y => tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 y
  have hrep : ∀ y : M,
      tensorRSChartESectionRepr (I := I) r s α
          (fun z : M => T.toSection z) y = ∑ p, c p y • bvec p := by
    intro y
    rw [Fintype.sum_prod_type]
    change tensorRSChartESectionRepr (I := I) r s α
        (fun z : M => T.toSection z) y =
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx y •
            tensorChartBasisElement (E := E) r s Idx Jdx
    exact tensorRSModel_eq_sum_basis (E := E) r s _
  have h := DifferentialGeometry.Analysis.Calculus.norm_le_sum_norm_of_eq_sum_smul
    (b := bvec)
    (f := fun y : M => tensorRSChartESectionRepr (I := I) r s α
      (fun z : M => T.toSection z) y) (c := c) (x := b) hrep
  refine h.trans ?_
  calc
    ∑ p : TensorCompIdx r s, ‖c p b‖ * ‖bvec p‖
        ≤ ∑ p : TensorCompIdx r s,
            ‖c p b‖ * tensorChartBasisNormConstant (E := E) r s := by
          refine Finset.sum_le_sum ?_
          intro p _
          exact mul_le_mul_of_nonneg_left
            (tensorChartBasisElement_norm_le (E := E) r s p.1 p.2)
            (norm_nonneg _)
    _ = ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            |tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx b| *
              tensorChartBasisNormConstant (E := E) r s := by
          rw [Fintype.sum_prod_type]
          simp [c, Real.norm_eq_abs]




omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem chart_pulled_tensor_repr_norm_le_chartComp_bounds
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g r s),
      ∀ {b : M}, b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ‖tensorRSChartESectionRepr (I := I) r s α
            (fun y : M => T.toSection y) b‖ ≤
          K * ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              |tensorChartComponentRaw (I := I) (M := M)
                g r s T α Idx Jdx b| ∧
        ‖fderiv ℝ
            (tensorRSChartESectionRepr (I := I) r s α
                (fun y : M => T.toSection y) ∘ (extChartAt I α).symm)
            (extChartAt I α b)‖ ≤
          K * ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              ‖fderiv ℝ (tensorChartComponentRaw (I := I) (M := M)
                  g r s T α Idx Jdx ∘ (extChartAt I α).symm)
                (extChartAt I α b)‖ := by
  classical
  set K_basis : ℝ := tensorChartBasisNormConstant (E := E) r s with hK_basis_def
  have hK_basis_nn : 0 ≤ K_basis :=
    tensorChartBasisNormConstant_nonneg (E := E) r s
  set K_set : Set M := tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) with hK_set_def
  have hK_sub : K_set ⊆ (chartAt H α).source :=
    (chartAtlasPOU_isSubordinate I M) α
  refine ⟨K_basis, hK_basis_nn, ?_⟩
  intro T b hb
  have hb_chart : b ∈ (chartAt H α).source := hK_sub hb
  refine ⟨?_, ?_⟩
  · refine le_trans
      (tensorRepr_norm_le_sum_components (I := I) (M := M)
        g r s T α b) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro Idx _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro Jdx _
    rw [mul_comm K_basis _]
  · refine le_trans
      (fderiv_repr_opNorm_le_sum_fderiv_components (I := I) (M := M)
        g r s T α (b := b) hb_chart) ?_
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
