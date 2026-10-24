import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.OperatorNorm
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartLeviCivitaParallelCLMOpNorm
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
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.BasisRepresentationBounds
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.Smoothness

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
lemma reprNorm_le_sum_components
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
  have h := DifferentialGeometry.Analysis.Calculus.norm_le_sum_norm_of_eq_sum_smul (b := bvec)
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

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_chartPulled_contDiffAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (N : ℕ) {b : M} (hb_chart : b ∈ (chartAt H α).source) :
    ContDiffAt ℝ N
      (fun y : E =>
        tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
          ((extChartAt I α).symm y))
      (extChartAt I α b) := by
  classical
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact hb_chart
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact hb_source
  have hU_open : IsOpen
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_image_isOpen (I := I) α
  have hx_mem : extChartAt I α b ∈
      (extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α :=
    ⟨b, hb_good, rfl⟩
  have hR : ContDiffAt ℝ ∞
      (fun y : E =>
        tensorRSChartESectionRepr (I := I) r s α
          (fun z : M => T.toSection z) ((extChartAt I α).symm y))
      (extChartAt I α b) :=
    (tensorRSChartESectionRepr_contDiffOn (I := I) T.toSection α).contDiffAt
      (hU_open.mem_nhds hx_mem)
  have hcomp : ContDiffAt ℝ ∞
      (fun y : E =>
        tensorChartComponentProjection (E := E) r s Idx Jdx
          (tensorRSChartESectionRepr (I := I) r s α
            (fun z : M => T.toSection z) ((extChartAt I α).symm y)))
      (extChartAt I α b) :=
    (tensorChartComponentProjection (E := E) r s Idx Jdx).contDiff.contDiffAt.comp
      (extChartAt I α b) hR
  have hN_le : (N : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (N : ℕ∞) ≤ ⊤)
  simpa [tensorChartComponentRaw_def, tensorTrivProj] using hcomp.of_le hN_le

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma chart_pulled_component_differentiableAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb_chart : b ∈ (chartAt H α).source) :
    DifferentiableAt ℝ
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx ∘
        (extChartAt I α).symm) (extChartAt I α b) :=
  (tensorChartComponentRaw_chartPulled_contDiffAt
    (I := I) (M := M) g r s T α Idx Jdx 1 hb_chart).differentiableAt (by norm_num)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma fderiv_repr_opNorm_le_sum_fderiv_components
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M) {b : M}
    (hb_chart : b ∈ (chartAt H α).source) :
    ‖fderiv ℝ
        (tensorRSChartESectionRepr (I := I) r s α
            (fun y : M => T.toSection y) ∘ (extChartAt I α).symm)
        (extChartAt I α b)‖ ≤
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          ‖fderiv ℝ (tensorChartComponentRaw (I := I) (M := M) g r s T α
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
  have hc : ∀ p, ContDiffAt ℝ 1 (c p) (extChartAt I α b) :=
    fun p => tensorChartComponentRaw_chartPulled_contDiffAt
      (I := I) (M := M) g r s T α p.1 p.2 1 hb_chart
  have h := DifferentialGeometry.Analysis.Calculus.norm_iteratedFDeriv_le_sum_norm_iteratedFDeriv_of_eq_sum_smul
    (b := bvec)
    (f := fun y : E => tensorRSChartESectionRepr (I := I) r s α
      (fun z : M => T.toSection z) ((extChartAt I α).symm y))
    (c := c) (N := 1) (x := extChartAt I α b) hrep hc
  rw [Fintype.sum_prod_type] at h
  change ‖fderiv ℝ
        (fun y : E =>
          tensorRSChartESectionRepr (I := I) r s α
            (fun z : M => T.toSection z) ((extChartAt I α).symm y))
        (extChartAt I α b)‖ ≤
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          ‖fderiv ℝ
            (fun y : E =>
              tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                ((extChartAt I α).symm y))
            (extChartAt I α b)‖ *
            ‖tensorChartBasisElement (E := E) r s Idx Jdx‖
  simpa only [bvec, c, norm_iteratedFDeriv_one] using h

end Elliptic
end Analysis
end DifferentialGeometry

end
