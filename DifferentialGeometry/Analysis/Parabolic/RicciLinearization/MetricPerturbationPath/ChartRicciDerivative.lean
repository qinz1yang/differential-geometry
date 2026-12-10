module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function MeasureTheory Bundle
open scoped Topology Manifold BigOperators ContDiff Matrix.Norms.Operator

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath



open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def realizedGramDeriv (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (α : M) (i j : Fin (Module.finrank ℝ E)) : E → ℝ :=
  fun y =>
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) α i j y -
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ') α i j y

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_chartGramOnE (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (α : M) (i j : Fin (Module.finrank ℝ E)) (y : E) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :
    HasDerivAt (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) α i j y)
      (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' α i j y) s₀ := by
  set F : ℝ :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ') α i j y with hF
  set G : ℝ :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) α i j y with hG
  have hSopen : IsOpen (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := metricPerturbationPathDomain_isOpen
  have heq : (fun s : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) α i j y)
      =ᶠ[nhds s₀] (fun s : ℝ => (1 - s) * F + s * G) := by
    filter_upwards [hSopen.mem_nhds hs₀] with s hs
    rw [hF, hG]
    exact metricPerturbationPath_chartGramOnE (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs α i j y
  have h1 : HasDerivAt (fun s : ℝ => (1 - s) * F) (-F) s₀ := by
    have := ((hasDerivAt_const s₀ (1 : ℝ)).sub (hasDerivAt_id s₀)).mul_const F
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => s * G) G s₀ := by
    simpa using (hasDerivAt_id s₀).mul_const G
  have hbase : HasDerivAt (fun s : ℝ => (1 - s) * F + s * G) (G - F) s₀ := by
    have hfun : (fun s : ℝ => (1 - s) * F + s * G) =
        (fun s : ℝ => (1 - s) * F) + fun s : ℝ => s * G := by
      rfl
    rw [hfun, show G - F = -F + G by ring]
    exact h1.add h2
  refine (hbase.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [realizedGramDeriv, hF, hG]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma realizedGramDeriv_eq_deriv (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (α : M) (i j : Fin (Module.finrank ℝ E)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :
    (fun y => deriv (fun s : ℝ =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) α i j y) s₀) =
      realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' α i j := by
  funext y
  exact (hasDerivAt_metricPerturbationPath_chartGramOnE (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' α i j y hs₀).deriv

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_chartInvGramOnE (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :
    HasDerivAt (fun s : ℝ => chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k l
      y)
      (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x k p y *
            realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q y *
            chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x q l y)) s₀ := by
  exact DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.MetricFamily.hasDerivAt_chartInvGramOnE_of_hasDerivAt
    (I := I) (gfam := metricPerturbationPath (I := I) g₀ T T' hδ hδ')
    (α := x) (f := realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) (s₀ := s₀)
    (fun p q z hz => hasDerivAt_metricPerturbationPath_chartGramOnE (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      x p q z hs₀) k l hy

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_partial_chartGramOnE (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (i j p : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :
    HasDerivAt
      (fun s : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j) y)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p
        (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j) y) s₀ := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' x
  have hjoint : ContDiffAt ℝ ∞
      (fun r : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) x i j r.2)
      (s₀, y) := hG i j hs₀ hy
  have hcomm := DifferentialGeometry.Analysis.hasDerivAt_partialDeriv_comm_of_contDiffAt
    (fun r : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) x i j r.2)
    p s₀ y hjoint
  refine hcomm.congr_deriv ?_
  congr 1
  exact realizedGramDeriv_eq_deriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j hs₀

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_chartChristoffelBracket (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :
    HasDerivAt (fun s : ℝ => chartChristoffelBracket (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j l y)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l j) y +
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l i) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j) y) s₀ := by
  have h1 := hasDerivAt_metricPerturbationPath_partial_chartGramOnE (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l j
    i
    hy hs₀
  have h2 := hasDerivAt_metricPerturbationPath_partial_chartGramOnE (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l i
    j
    hy hs₀
  have h3 := hasDerivAt_metricPerturbationPath_partial_chartGramOnE (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j
    l
    hy hs₀
  have hsum := (h1.add h2).sub h3
  have heq : (fun s : ℝ => chartChristoffelBracket (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j l y) =
      (fun s : ℝ =>
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l j) y +
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x l i) y -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j) y) := by
    funext s; rw [chartChristoffelBracket]
  rw [heq]; exact hsum

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_chartChristoffel (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :
    HasDerivAt (fun s : ℝ => ChartBridge.Christoffel.chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j
      k y)
      ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x k p y *
                realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q y *
                chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x q l y)) *
            chartChristoffelBracket (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x i j l y +
          chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x k l y *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l j) y +
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l i) y -
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j) y))) s₀ := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' x
  have h := DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.MetricFamily.hasDerivAt_chartChristoffel
    (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ') x
    (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) s₀
    (fun p q z hz => hasDerivAt_metricPerturbationPath_chartGramOnE (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      x p q z hs₀)
    (fun p q z hz => hG p q hs₀ hz) i j k hy
  convert h using 1
  rw [Finset.sum_add_distrib, mul_add]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_partial_chartChristoffel (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (m i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :
    HasDerivAt
      (fun s : ℝ => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (fun y' => ChartBridge.Christoffel.chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j k y') y)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (fun y' => deriv (fun s : ℝ =>
          ChartBridge.Christoffel.chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j k y') s₀) y)
            s₀ := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' x
  have hjoint : ContDiffAt ℝ ∞
      (fun r : ℝ × E =>
        ChartBridge.Christoffel.chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) x i j k r.2) (s₀, y) :=
    DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartChristoffel_joint_contDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ') x hG i j k hs₀ hy
  exact DifferentialGeometry.Analysis.hasDerivAt_partialDeriv_comm_of_contDiffAt
    (fun r : ℝ × E =>
      ChartBridge.Christoffel.chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) x i j k r.2) m s₀ y hjoint

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_chartRiemannTensor (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (i j k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :
    HasDerivAt
      (fun s : ℝ => chartRiemannTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j k l y)
      (deriv (fun s : ℝ =>
        chartRiemannTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j k l y) s₀)
          s₀ := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' x
  have hjoint : ContDiffAt ℝ ∞
      (fun r : ℝ × E =>
        chartRiemannTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) x i j k l r.2)
      (s₀, y) :=
    DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartRiemannTensor_joint_contDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ') x hG i j k l hs₀ hy
  have hcomp : (fun s : ℝ =>
        chartRiemannTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j k l y) =
      (fun r : ℝ × E =>
        chartRiemannTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) x i j k l r.2)
        ∘ (fun s : ℝ => (s, y)) := by funext s; rfl
  rw [hcomp]
  exact ((hjoint.comp s₀ ((contDiffAt_id).prodMk contDiffAt_const)).differentiableAt
    (by simp)).hasDerivAt

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_chartRicciTensor (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :
    HasDerivAt
      (fun s : ℝ => chartRicciTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i k y)
      (∑ j : Fin (Module.finrank ℝ E),
        deriv (fun s : ℝ =>
          chartRiemannTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j k j y) s₀)
            s₀ := by
  have heq : (fun s : ℝ =>
        chartRicciTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i k y) =
      (fun s : ℝ => ∑ j : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j k j y) := by
    funext s; rw [chartRicciTensor_def]
  rw [heq]
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  exact hasDerivAt_metricPerturbationPath_chartRiemannTensor (I := I) g₀ T T' hδ hδ' x i j k j hy
    hs₀

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem hasDerivAt_realizedRicciChartSum (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (v w : TangentSpace I x) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (realizedRicciChartSum (I := I) g₀ T T' hδ hδ' x v w)
      (∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) k *
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) i *
          (∑ j : Fin (Module.finrank ℝ E),
            deriv (fun s : ℝ =>
              chartRiemannTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j k j
                (extChartAt I x x)) s₀)) s₀ := by
  have hmem : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    abs_convex_smallConstant_lt_one hδ_lt hδ'_lt ⟨hs₀.1.le, hs₀.2.le⟩
  have hy : (extChartAt I x x) ∈ interior (extChartAt I x).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) x (mem_extChartAt_target x)
  have hbody : (realizedRicciChartSum (I := I) g₀ T T' hδ hδ' x v w) =
      (fun s : ℝ => ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr v) k *
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr w) i *
          chartRicciTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i k
            (extChartAt I x x)) := by
    funext s; rw [realizedRicciChartSum]
  rw [hbody]
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  exact (hasDerivAt_metricPerturbationPath_chartRicciTensor (I := I) g₀ T T' hδ hδ' x i k hy
    hmem).const_mul _



end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

end
