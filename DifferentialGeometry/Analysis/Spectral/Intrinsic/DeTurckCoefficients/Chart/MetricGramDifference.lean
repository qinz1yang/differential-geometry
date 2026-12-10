module

public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGramDifference
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.GramDifference
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.Algebra.Ring.Real

public section


noncomputable section

open Bundle Manifold Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem chartGramMatrix_realize_apply
    (g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g_bg 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g_bg (ccTensorBilinSymm (I := I) g_bg T) δ)
    (α x : M) (a b : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (tensorSectionRealizeMetric (I := I) g_bg T hδ_lt hδ) α x a b =
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g_bg α x a b +
        ccTensorBilinSymm (I := I) g_bg T x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α a x)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α b x) := by
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply,
    tensorSectionRealizeMetric_inner (I := I) g_bg T hδ_lt hδ x]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
omit [T2Space M] in
private lemma tensorChartComponentRaw_zero_two_eq_bilin
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (a b : Fin (Module.finrank ℝ E)) :
    tensorChartComponentRaw (I := I) (M := M) g 0 2 T α
        (![] : Fin 0 → Fin (Module.finrank ℝ E)) ![a, b] x =
      MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g T x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α a x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α b x) := by
  let u : Tensor0SSpace 0 I x :=
    ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)
  rw [tensorChartComponentRaw_eq_chartFrame (I := I) (M := M) g 0 2 T α hx]
  have hframe : chartFrameBasisModel (I := I) (M := M) α x 0
      (![] : Fin 0 → Fin (Module.finrank ℝ E)) = u := by
    apply ContinuousMultilinearMap.ext
    intro v
    have h := chartFrameBasisModel_apply (I := I) (M := M) α x 0
      (![] : Fin 0 → Fin (Module.finrank ℝ E)) v
    rw [Fin.prod_univ_zero] at h
    change chartFrameBasisModel (I := I) (M := M) α x 0 ![] v = u v
    rw [h]
    rfl
  rw [hframe]
  have hvec : (fun j : Fin 2 =>
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α
        ((![a, b] : Fin 2 → Fin (Module.finrank ℝ E)) j) x) =
      ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α a x,
        DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α b x] := by
    funext j
    fin_cases j <;> rfl
  rw [hvec]
  change Tensor0SSpace.toModel ((T.toSection x) u)
      ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α a x,
        DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α b x] =
    MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g T x
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α a x)
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α b x)
  rw [MetricRealization.Reconstruction.ccTensorBilin_apply]
  change Tensor0SSpace.toModel ((T.toSection x) u)
      ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α a x,
        DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α b x] =
    Tensor0SSpace.toModel (Mixed.ccTensorMultilinear (I := I) g T x)
      ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α a x,
        DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α b x]
  rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem chartGramOnE_realize_sub_eq_symm_rawComponent_two
    (g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g_bg 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g_bg (ccTensorBilinSymm (I := I) g_bg T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g_bg (ccTensorBilinSymm (I := I) g_bg T') δ')
    (α : M) (a b : Fin (Module.finrank ℝ E)) (y : E)
    (hp : (extChartAt I α).symm y ∈ (chartAt H α).source) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (tensorSectionRealizeMetric (I := I) g_bg T hδ_lt hδ) α a b y -
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (tensorSectionRealizeMetric (I := I) g_bg T' hδ'_lt hδ') α a b y =
      (1 / 2 : ℝ) *
        (tensorChartComponentRaw (I := I) (M := M) g_bg 0 2 (T - T') α
            ![] ![a, b] ((extChartAt I α).symm y) +
          tensorChartComponentRaw (I := I) (M := M) g_bg 0 2 (T - T') α
            ![] ![b, a] ((extChartAt I α).symm y)) := by
  have hgen := DifferentialGeometry.Geometry.Metric.chartGramOnE_sub_eq_chartGramOnE_metricDifference
    (I := I) (tensorSectionRealizeMetric (I := I) g_bg T hδ_lt hδ)
    (tensorSectionRealizeMetric (I := I) g_bg T' hδ'_lt hδ') α a b
    (Set.mem_univ y)
  refine hgen.trans ?_
  dsimp only
  rw [Tensor0SSpace.sub_apply,
    DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply, DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply,
    tensorSectionRealizeMetric_inner, tensorSectionRealizeMetric_inner,
    ccTensorBilinSymm_apply, ccTensorBilinSymm_apply,
    tensorChartComponentRaw_zero_two_eq_bilin (I := I) g_bg (T - T') α hp a b,
    tensorChartComponentRaw_zero_two_eq_bilin (I := I) g_bg (T - T') α hp b a,
    MetricRealization.Perturbation.ccTensorBilin_sub, MetricRealization.Perturbation.ccTensorBilin_sub]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem chartGramOnE_realize_sub_eq_symm_rawComponent
    (g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g_bg 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g_bg (ccTensorBilinSymm (I := I) g_bg T) δ)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g_bg (ccTensorBilinSymm (I := I) g_bg T') δ)
    (α : M) (a b : Fin (Module.finrank ℝ E)) (y : E)
    (hp : (extChartAt I α).symm y ∈ (chartAt H α).source) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (tensorSectionRealizeMetric (I := I) g_bg T hδ_lt hδ) α a b y -
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (tensorSectionRealizeMetric (I := I) g_bg T' hδ_lt hδ') α a b y =
      (1 / 2 : ℝ) *
        (tensorChartComponentRaw (I := I) (M := M) g_bg 0 2 (T - T') α
            ![] ![a, b] ((extChartAt I α).symm y) +
          tensorChartComponentRaw (I := I) (M := M) g_bg 0 2 (T - T') α
            ![] ![b, a] ((extChartAt I α).symm y)) :=
  chartGramOnE_realize_sub_eq_symm_rawComponent_two (I := I) (M := M)
    g_bg T T' hδ_lt hδ hδ_lt hδ' α a b y hp




end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart

end
