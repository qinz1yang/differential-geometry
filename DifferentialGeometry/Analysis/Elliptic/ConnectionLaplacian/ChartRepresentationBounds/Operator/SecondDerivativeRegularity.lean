module

public import DifferentialGeometry.Geometry.Connection.Laplacian.Iterates
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.Smoothness
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Geometry.Metric.Coordinates.LowerAllUpperIndices

@[expose] public section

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

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
lemma contDiffOn_tensorRSChartESectionRepr_rawTensorConnLapSmooth
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : SmoothCcTensor g r s) :
    ContDiffOn ℝ ∞
      (tensorRSChartESectionRepr (I := I) r s α
          (fun y : M =>
            (rawTensorConnLapSmooth (I := I) g r s T).toSection y) ∘
        (extChartAt I α).symm)
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) := by
  change ContDiffOn ℝ ∞
    (fun y : E => tensorRSChartESectionRepr (I := I) r s α
      (fun x : M => (rawTensorConnLapSmooth (I := I) g r s T).toSection x)
      ((extChartAt I α).symm y))
    ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α)
  exact tensorRSChartESectionRepr_contDiffOn (I := I)
    (rawTensorConnLapSmooth (I := I) g r s T).toSection α

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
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
  have hU_open : IsOpen
      ((extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_image_isOpen (I := I) α
  have hx_mem : extChartAt I α b ∈
      (extChartAt I α) '' chartLeviCivitaGoodSet (I := I) α :=
    ⟨b, hb_good, rfl⟩
  have hN_le : (N : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (N : ℕ∞) ≤ ⊤)
  exact ((contDiffOn_tensorRSChartESectionRepr_rawTensorConnLapSmooth
    (I := I) (M := M) g r s α T).contDiffAt
      (hU_open.mem_nhds hx_mem)).of_le hN_le

end Elliptic
end Analysis
end DifferentialGeometry

end
