module

public import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.OrderDropping
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.GramDifference
public import DifferentialGeometry.Geometry.TensorField.Mixed.Fiber
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.SecondDerivative
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section


open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.MetricJets




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local instance ChartBounds.tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

def reprDiffChartCompOnE (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    {u₁ u₂ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ}
    (hu₁ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₁)
      (hu₂ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₂)
    (α : M) (l b : Fin (Module.finrank ℝ E)) : E → ℝ :=
  fun y =>
    Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g_bg
      (Perturbation.realizableRepr (I := I) g_bg hu₁ - Perturbation.realizableRepr (I := I) g_bg hu₂)
      ((extChartAt I α).symm y)
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l ((extChartAt I α).symm y))
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α b ((extChartAt I α).symm y))

omit [BoundarylessManifold I M] in
theorem chartGramOnE_realizeMetricAt_sub_funext
    (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    {u₁ u₂ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ}
    (hu₁ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₁)
      (hu₂ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₂)
    (α : M) (l b : Fin (Module.finrank ℝ E)) :
    (fun y : E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₁) α l b y -
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α l b y) =
      reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b := by
  funext y
  rw [reprDiffChartCompOnE]
  exact Perturbation.chartGramOnE_realizeMetricAt_sub_eq_reprDiff (I := I) g_bg hu₁ hu₂ α l b y

omit [BoundarylessManifold I M] in
theorem chartGramMatrix_realizeMetricAt_sub_eq_reprDiffComp
    (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    {u₁ u₂ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ}
    (hu₁ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₁)
      (hu₂ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₂)
    (α : M) (l b : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₁) α
          ((extChartAt I α).symm y) l b -
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α
          ((extChartAt I α).symm y) l b =
      reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b y := by
  rw [reprDiffChartCompOnE]
  exact Perturbation.chartGramMatrix_realizeMetricAt_sub_eq_reprDiff (I := I) g_bg hu₁ hu₂
    α ((extChartAt I α).symm y) l b

omit [BoundarylessManifold I M] in
theorem partialDeriv_chartGramOnE_realizeMetricAt_sub_eq
    (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    {u₁ u₂ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ}
    (hu₁ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₁)
      (hu₂ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₂)
    (α : M) (a l b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior ((extChartAt I α).target : Set E)) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₁) α l b) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α l b) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
        (reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b) y := by
  rw [← chartGramOnE_realizeMetricAt_sub_funext (I := I) g_bg hu₁ hu₂ α l b]
  rw [DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv, ← sub_apply]
  congr 1
  exact (fderiv_sub
    (chartGramOnE_differentiableAt_int (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₁) α l b hy)
    (chartGramOnE_differentiableAt_int (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α l b hy)).symm

omit [BoundarylessManifold I M] in
theorem partialDeriv2_chartGramOnE_realizeMetricAt_sub_eq
    (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    {u₁ u₂ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ}
    (hu₁ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₁)
      (hu₂ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₂)
    (α : M) (c a l b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior ((extChartAt I α).target : Set E)) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₁) α l b)) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α l b)) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
          (reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b)) y := by
  have hop : IsOpen (interior ((extChartAt I α).target : Set E)) := isOpen_interior
  have h_eqOn : Set.EqOn
      (fun z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₁) α l b) z -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α l b) z)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b))
      (interior ((extChartAt I α).target : Set E)) := by
    intro z hz
    exact partialDeriv_chartGramOnE_realizeMetricAt_sub_eq (I := I) g_bg hu₁ hu₂ α a l b hz
  rw [DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv, DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv, ← sub_apply]
  have hfd_sub :
      fderiv ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₁) α l b)) y -
        fderiv ℝ (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α l b)) y =
      fderiv ℝ (fun z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₁) α l b) z -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α l b) z) y :=
    (fderiv_sub
      (differentiableAt_partialDeriv_chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₁)
        α a l b hy)
      (differentiableAt_partialDeriv_chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₂)
        α a l b hy)).symm
  rw [hfd_sub]
  have hev : (fun z => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₁) α l b) z -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α l b) z)
      =ᶠ[nhds y]
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨interior ((extChartAt I α).target : Set E), hop.mem_nhds hy, h_eqOn⟩
  rw [hev.fderiv_eq]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace
  Bundle.continuousMultilinearMap.mixedInstNormedAddCommGroup
  Bundle.continuousMultilinearMap.mixedInstNormedSpace in
def iteratedCovGradJetSum (g_bg : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g_bg 0 2) (x : M) : ℝ :=
  ∑ j ∈ Finset.range 3,
    (letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g_bg 0 (2 + j)
    ‖(CovariantGradient.iteratedCovGrad (I := I) (M := M) g_bg 0 2 j S).toSection x‖)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace
  Bundle.continuousMultilinearMap.mixedInstNormedAddCommGroup
  Bundle.continuousMultilinearMap.mixedInstNormedSpace in
omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
lemma iteratedCovGradJetSum_nonneg (g_bg : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g_bg 0 2) (x : M) :
    0 ≤ iteratedCovGradJetSum (I := I) g_bg S x := by
  rw [iteratedCovGradJetSum]
  refine Finset.sum_nonneg (fun j _ => ?_)
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g_bg 0 (2 + j)
  exact norm_nonneg _

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace
  Bundle.continuousMultilinearMap.mixedInstNormedAddCommGroup
  Bundle.continuousMultilinearMap.mixedInstNormedSpace in
omit [BoundarylessManifold I M] in
theorem iteratedCovGradJetSum_le_toHs (g_bg : SmoothRiemannianMetric I M) (k : ℕ)
    (h_super : 2 * k > Module.finrank ℝ E + 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : SmoothCcTensor g_bg 0 2) (x : M),
      iteratedCovGradJetSum (I := I) g_bg S x ≤
        C * ‖TensorHilbert.Hilbert.toHs (g := g_bg) (r := 0) (s := 2) (2 * k) S‖ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    iteratedCovGrad_toSobolev_embedding_C2_singleNorm (I := I) (M := M) g_bg k h_super
  refine ⟨C, hC_pos, fun S x => ?_⟩
  rw [iteratedCovGradJetSum]
  exact hC S x

omit [BoundarylessManifold I M] in
theorem chartMetricJet2DiffSum_realizeMetricAt_le_iteratedCovGradJetSum
    (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    {u₁ u₂ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ}
    (hu₁ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₁)
      (hu₂ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₂)
    (α : M) {K : Set E} (hKsub : K ⊆ interior ((extChartAt I α).target : Set E))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hcovgrad_jet_bound : ∀ y ∈ K, ∀ l b : Fin (Module.finrank ℝ E),
      |reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b y| ≤
          C₀ * iteratedCovGradJetSum (I := I) g_bg
            (Perturbation.realizableRepr (I := I) g_bg hu₁ - Perturbation.realizableRepr (I := I) g_bg hu₂)
            ((extChartAt I α).symm y) ∧
        (∀ a : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
              (reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b) y| ≤
            C₀ * iteratedCovGradJetSum (I := I) g_bg
              (Perturbation.realizableRepr (I := I) g_bg hu₁ - Perturbation.realizableRepr (I := I) g_bg hu₂)
              ((extChartAt I α).symm y)) ∧
        (∀ c a : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
                (reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b)) y| ≤
            C₀ * iteratedCovGradJetSum (I := I) g_bg
              (Perturbation.realizableRepr (I := I) g_bg hu₁ - Perturbation.realizableRepr (I := I) g_bg hu₂)
              ((extChartAt I α).symm y))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K,
      DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
          (Perturbation.realizeMetricAt (I := I) g_bg u₁) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α y ≤
        C * iteratedCovGradJetSum (I := I) g_bg
          (Perturbation.realizableRepr (I := I) g_bg hu₁ - Perturbation.realizableRepr (I := I) g_bg hu₂)
          ((extChartAt I α).symm y) := by
  classical
  set n : ℕ := Module.finrank ℝ E
  set S : SmoothCcTensor g_bg 0 2 :=
    Perturbation.realizableRepr (I := I) g_bg hu₁ - Perturbation.realizableRepr (I := I) g_bg hu₂ with hS_def
  set Ncard : ℝ := (Fintype.card ((Fin n) × (Fin n)) : ℝ)
    + (Fintype.card ((Fin n) × (Fin n) × (Fin n)) : ℝ)
    + (Fintype.card ((Fin n) × (Fin n) × (Fin n) × (Fin n)) : ℝ) with hNcard_def
  have hNcard_nn : 0 ≤ Ncard := by
    rw [hNcard_def]; positivity
  refine ⟨C₀ * Ncard, mul_nonneg hC₀ hNcard_nn, ?_⟩
  intro y hy
  set R : ℝ := iteratedCovGradJetSum (I := I) g_bg S ((extChartAt I α).symm y) with hR_def
  have : 0 ≤ R := iteratedCovGradJetSum_nonneg (I := I) g_bg S _
  have : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M)
        (Perturbation.realizeMetricAt (I := I) g_bg u₁) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α
        ((extChartAt I α).symm y) ≤
      (Fintype.card ((Fin n) × (Fin n)) : ℝ) * (C₀ * R) := by
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum, Matrix.entrywiseL1]
    calc ∑ pq : (Fin n) × (Fin n),
            |(DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₁) α
                  ((extChartAt I α).symm y) -
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α
                  ((extChartAt I α).symm y)) pq.1 pq.2|
        = ∑ pq : (Fin n) × (Fin n),
            |reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α pq.1 pq.2 y| := by
          refine Finset.sum_congr rfl (fun pq _ => ?_)
          rw [Matrix.sub_apply]
          rw [chartGramMatrix_realizeMetricAt_sub_eq_reprDiffComp (I := I) g_bg hu₁ hu₂
            α pq.1 pq.2 y]
      _ ≤ ∑ _pq : (Fin n) × (Fin n), C₀ * R :=
          Finset.sum_le_sum (fun pq _ => (hcovgrad_jet_bound y hy pq.1 pq.2).1)
      _ = (Fintype.card ((Fin n) × (Fin n)) : ℝ) * (C₀ * R) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartialDiffSum (I := I) (M := M)
        (Perturbation.realizeMetricAt (I := I) g_bg u₁) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α y ≤
      (Fintype.card ((Fin n) × (Fin n) × (Fin n)) : ℝ) * (C₀ * R) := by
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartialDiffSum]
    calc ∑ p : (Fin n) × (Fin n) × (Fin n),
            DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartialAbsDiffEntry (I := I) (M := M)
              (Perturbation.realizeMetricAt (I := I) g_bg u₁) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α y p
        = ∑ p : (Fin n) × (Fin n) × (Fin n),
            |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.2.1
              (reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α p.1 p.2.2) y| := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartialAbsDiffEntry,
            partialDeriv_chartGramOnE_realizeMetricAt_sub_eq (I := I) g_bg hu₁ hu₂
              α p.2.1 p.1 p.2.2 (hKsub hy)]
      _ ≤ ∑ _p : (Fin n) × (Fin n) × (Fin n), C₀ * R :=
          Finset.sum_le_sum (fun p _ => (hcovgrad_jet_bound y hy p.1 p.2.2).2.1 p.2.1)
      _ = (Fintype.card ((Fin n) × (Fin n) × (Fin n)) : ℝ) * (C₀ * R) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial2DiffSum (I := I) (M := M)
        (Perturbation.realizeMetricAt (I := I) g_bg u₁) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α y ≤
      (Fintype.card ((Fin n) × (Fin n) × (Fin n) × (Fin n)) : ℝ) * (C₀ * R) := by
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial2DiffSum]
    calc ∑ p : (Fin n) × (Fin n) × (Fin n) × (Fin n),
            DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial2AbsDiffEntry (I := I) (M := M)
              (Perturbation.realizeMetricAt (I := I) g_bg u₁) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α y p
        = ∑ p : (Fin n) × (Fin n) × (Fin n) × (Fin n),
            |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.2.1
                (reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α p.2.2.1 p.2.2.2)) y| := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial2AbsDiffEntry,
            partialDeriv2_chartGramOnE_realizeMetricAt_sub_eq (I := I) g_bg hu₁ hu₂
              α p.1 p.2.1 p.2.2.1 p.2.2.2 (hKsub hy)]
      _ ≤ ∑ _p : (Fin n) × (Fin n) × (Fin n) × (Fin n), C₀ * R :=
          Finset.sum_le_sum (fun p _ =>
            (hcovgrad_jet_bound y hy p.2.2.1 p.2.2.2).2.2 p.1 p.2.1)
      _ = (Fintype.card ((Fin n) × (Fin n) × (Fin n) × (Fin n)) : ℝ) * (C₀ * R) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum, DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet1DiffSum]
  calc DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M)
          (Perturbation.realizeMetricAt (I := I) g_bg u₁) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α
          ((extChartAt I α).symm y)
        + DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartialDiffSum (I := I) (M := M)
          (Perturbation.realizeMetricAt (I := I) g_bg u₁) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α y
        + DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramPartial2DiffSum (I := I) (M := M)
          (Perturbation.realizeMetricAt (I := I) g_bg u₁) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α y
      ≤ (Fintype.card ((Fin n) × (Fin n)) : ℝ) * (C₀ * R)
          + (Fintype.card ((Fin n) × (Fin n) × (Fin n)) : ℝ) * (C₀ * R)
          + (Fintype.card ((Fin n) × (Fin n) × (Fin n) × (Fin n)) : ℝ) * (C₀ * R) := by
        gcongr
    _ = C₀ * Ncard * R := by rw [hNcard_def]; ring

omit [BoundarylessManifold I M] in
theorem chartMetricJet2DiffSum_realizeMetricAt_le_toHs_of_covariant_jet_bound
    (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    {u₁ u₂ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ}
    (hu₁ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₁)
      (hu₂ : Perturbation.isRealizableMetricPerturbationAt (I := I) g_bg u₂)
    (α : M) {K : Set E} (hKsub : K ⊆ interior ((extChartAt I α).target : Set E))
    (k : ℕ) (h_super : 2 * k > Module.finrank ℝ E + 4)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hcovgrad_jet_bound : ∀ y ∈ K, ∀ l b : Fin (Module.finrank ℝ E),
      |reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b y| ≤
          C₀ * iteratedCovGradJetSum (I := I) g_bg
            (Perturbation.realizableRepr (I := I) g_bg hu₁ - Perturbation.realizableRepr (I := I) g_bg hu₂)
            ((extChartAt I α).symm y) ∧
        (∀ a : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
              (reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b) y| ≤
            C₀ * iteratedCovGradJetSum (I := I) g_bg
              (Perturbation.realizableRepr (I := I) g_bg hu₁ - Perturbation.realizableRepr (I := I) g_bg hu₂)
              ((extChartAt I α).symm y)) ∧
        (∀ c a : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a
                (reprDiffChartCompOnE (I := I) g_bg hu₁ hu₂ α l b)) y| ≤
            C₀ * iteratedCovGradJetSum (I := I) g_bg
              (Perturbation.realizableRepr (I := I) g_bg hu₁ - Perturbation.realizableRepr (I := I) g_bg hu₂)
              ((extChartAt I α).symm y))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K,
      DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
          (Perturbation.realizeMetricAt (I := I) g_bg u₁) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α y ≤
        C * ‖TensorHilbert.Hilbert.toHs (g := g_bg) (r := 0) (s := 2) (2 * k)
          (Perturbation.realizableRepr (I := I) g_bg hu₁ - Perturbation.realizableRepr (I := I) g_bg hu₂)‖ := by
  classical
  set S : SmoothCcTensor g_bg 0 2 :=
    Perturbation.realizableRepr (I := I) g_bg hu₁ - Perturbation.realizableRepr (I := I) g_bg hu₂ with hS_def
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    chartMetricJet2DiffSum_realizeMetricAt_le_iteratedCovGradJetSum (I := I) g_bg hu₁ hu₂
      α hKsub hC₀ hcovgrad_jet_bound
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    iteratedCovGradJetSum_le_toHs (I := I) g_bg k h_super
  refine ⟨C₁ * C₂, mul_nonneg hC₁_nn hC₂_pos.le, ?_⟩
  intro y hy
  set N : ℝ := ‖TensorHilbert.Hilbert.toHs (g := g_bg) (r := 0) (s := 2) (2 * k) S‖ with hN_def
  have : 0 ≤ N := norm_nonneg _
  calc DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
          (Perturbation.realizeMetricAt (I := I) g_bg u₁) (Perturbation.realizeMetricAt (I := I) g_bg u₂) α y
      ≤ C₁ * iteratedCovGradJetSum (I := I) g_bg S ((extChartAt I α).symm y) := hC₁ y hy
    _ ≤ C₁ * (C₂ * N) :=
        mul_le_mul_of_nonneg_left (hC₂ S ((extChartAt I α).symm y)) hC₁_nn
    _ = C₁ * C₂ * N := by ring




end DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.MetricJets

end
