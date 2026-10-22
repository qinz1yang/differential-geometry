import Mathlib
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalizedFrame.Basic
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.HigherDerivative
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.SecondDerivative
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.Tensor
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Operator.ComponentSecondDerivative
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Operator.Factorization
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Operator.Representation
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Iterates
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.ChartPullbackFirstDerivative
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.ChartPullbackFormula
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.IntrinsicFirstDerivative
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.OperatorNorm
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.SlotCorrection.FirstDerivative
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.SlotCorrection.Kernel
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.Defs
import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.FDerivDecomp
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
import DifferentialGeometry.Geometry.Connection.Laplacian.TensorConnLaplacianChart

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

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
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma raw_reprT_contDiffOn_goodSet
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : SmoothCcTensor g r s) :
    ContDiffOn ℝ ∞
      (tensorRSChartESectionRepr (I := I) r s α
          (fun y : M =>
            (rawTensorConnLapSmooth (I := I) g r s T).toSection y) ∘
        (extChartAt I α).symm)
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  classical
  let _h_top : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _h_fib : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  generalize rawTensorConnLapSmooth (I := I) g r s T = S
  have hsmooth_total :
      ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun x : M =>
          TotalSpace.mk' (TensorRSModel r s ℝ E) x (S.toSection x)) :=
    S.toSection.contMDiff
  let e := trivializationAt (TensorRSModel r s ℝ E)
    (fun x : M => TensorRSSpace r s I x) α
  have hbase : e.baseSet = (chartAt H α).source := by
    change ((trivializationAt (Tensor0SModel r ℝ E)
        (fun x : M => Tensor0SSpace r I x) α).baseSet) ∩
        ((trivializationAt (Tensor0SModel s ℝ E)
          (fun x : M => Tensor0SSpace s I x) α).baseSet) =
          (chartAt H α).source
    change (trivializationAt E (TangentSpace I) α).baseSet ∩
          (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source
    rw [Set.inter_self]
    rfl
  have hrewrite := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
    (e := e)).mp hsmooth_total.contMDiffOn
  rw [hbase] at hrewrite
  have hcenter_of_mass_on_source :
      ContMDiffOn I (𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
        (fun b : M => tensorRSChartESectionRepr (I := I) r s α
          (fun y : M => S.toSection y) b)
        ((chartAt H α).source) := by
    refine ContMDiffOn.congr hrewrite ?_
    intro x hx
    have hx_base : x ∈ e.baseSet := by
      rw [hbase]; exact hx
    change e.linearMapAt ℝ x (S.toSection x) = _
    rw [Bundle.Trivialization.linearMapAt_apply, ite_eq_left hx_base]
  have hsymm_on :
      ContMDiffOn 𝓘(ℝ, E) I (∞ : WithTop ℕ∞)
        (extChartAt I α).symm (extChartAt I α).target :=
    contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := α)
  have hmaps : Set.MapsTo (extChartAt I α).symm
      (extChartAt I α).target (chartAt H α).source := by
    intro y hy
    have hx := (extChartAt I α).map_target hy
    rwa [extChartAt_source] at hx
  have hcomp := hcenter_of_mass_on_source.comp hsymm_on hmaps
  rw [contMDiffOn_iff_contDiffOn] at hcomp
  refine hcomp.mono ?_
  rintro z ⟨x, hx_good, rfl⟩
  exact interior_subset
    (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx_good)

omit [CompactSpace M] [SigmaCompactSpace M] in
theorem rawTensorRepr_chart_pulled_contDiffOn_goodSet_image
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : SmoothCcTensor g r s) :
    ContDiffOn ℝ ∞
      (tensorRSChartESectionRepr (I := I) r s α
          (fun y : M =>
            (rawTensorConnLapSmooth (I := I) g r s T).toSection y) ∘
        (extChartAt I α).symm)
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) :=
  raw_reprT_contDiffOn_goodSet (I := I) (M := M) g r s α T

omit [CompactSpace M] [SigmaCompactSpace M] in
theorem rawTensorRepr_chart_pulled_contDiffAt_goodSet
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : SmoothCcTensor g r s) (N : ℕ) {b : M}
    (hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    ContDiffAt ℝ N
      (tensorRSChartESectionRepr (I := I) r s α
          (fun y : M =>
            (rawTensorConnLapSmooth (I := I) g r s T).toSection y) ∘
        (extChartAt I α).symm)
      (extChartAt I α b) := by
  classical
  have hU_open : IsOpen
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_image_isOpen (I := I) α
  have hx_mem : extChartAt I α b ∈
      (extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α :=
    ⟨b, hb_good, rfl⟩
  have hcd : ContDiffOn ℝ ∞
      (tensorRSChartESectionRepr (I := I) r s α
          (fun y : M =>
            (rawTensorConnLapSmooth (I := I) g r s T).toSection y) ∘
        (extChartAt I α).symm)
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) :=
    rawTensorRepr_chart_pulled_contDiffOn_goodSet_image
      (I := I) (M := M) g r s α T
  have hat : ContDiffAt ℝ ∞
      (tensorRSChartESectionRepr (I := I) r s α
          (fun y : M =>
            (rawTensorConnLapSmooth (I := I) g r s T).toSection y) ∘
        (extChartAt I α).symm)
      (extChartAt I α b) :=
    hcd.contDiffAt (hU_open.mem_nhds hx_mem)
  have hN_le : (N : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (N : ℕ∞) ≤ ⊤)
  exact hat.of_le hN_le

end Elliptic
end Analysis
end DifferentialGeometry

end
