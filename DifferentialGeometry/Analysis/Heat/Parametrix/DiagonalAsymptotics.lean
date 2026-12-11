module

public import DifferentialGeometry.Analysis.Heat.Parametrix.BranchKernelComparison
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed

public section

section

open Bundle Set Filter
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Analysis.Heat.Parametrix

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent (IsMetricNorm)
open DifferentialGeometry.Geometry.Exponential.Inverse.Branch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem cutoffHeatParametrix_one_centre
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (hB : (0 : E) ∈ B.hom.source)
    {χ : M → ℝ} (hχ : χ p = 1) (t : ℝ) :
    cutoffHeatParametrix g B χ 1 t p =
      (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (1 + t * Geometry.Curvature.metricScalarAt g p / 6) := by
  have he := DifferentialGeometry.Geometry.Exponential.Inverse.branchEnergy_exp B (u := (0 : TangentSpace I p))
    (by simpa only [map_zero] using hB)
  have he0 : DifferentialGeometry.Geometry.Exponential.Inverse.branchEnergy g B p = 0 := by
    simpa only [DifferentialGeometry.Geometry.Exponential.expMapIntrinsic_zero, map_zero, mul_zero] using he
  rw [cutoffHeatParametrix, hχ, one_mul, heatParametrix, he0]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    heatParametrixCoefficient_zero_centre, heatParametrixCoefficient_one_centre]
  ring

theorem cutoffHeatParametrix_one_centre_of_finrank_eq_two
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (hn : Module.finrank ℝ E = 2) (B : ExponentialInverseBranch g hEnorm p)
    (hB : (0 : E) ∈ B.hom.source) {χ : M → ℝ} (hχ : χ p = 1) (t : ℝ) :
    cutoffHeatParametrix g B χ 1 t p =
      (4 * Real.pi * t)⁻¹ * (1 + t * Geometry.Curvature.metricScalarAt g p / 6) := by
  rw [cutoffHeatParametrix_one_centre B hB hχ t, hn]
  norm_num only [Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

theorem cutoffHeatParametrix_one_centre_sub_of_finrank_eq_two
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (hn : Module.finrank ℝ E = 2) (B : ExponentialInverseBranch g hEnorm p)
    (hB : (0 : E) ∈ B.hom.source) {χ : M → ℝ} (hχ : χ p = 1)
    {t : ℝ} (ht : t ≠ 0) :
    cutoffHeatParametrix g B χ 1 t p - 1 / (4 * Real.pi * t) =
      Geometry.Curvature.metricScalarAt g p / (24 * Real.pi) := by
  rw [cutoffHeatParametrix_one_centre_of_finrank_eq_two hn B hB hχ t]
  field_simp
  ring

private theorem tendsto_sub_cutoffHeatParametrix_of_error_le_mul
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (hn : Module.finrank ℝ E = 2) (B : ExponentialInverseBranch g hEnorm p)
    (hB : (0 : E) ∈ B.hom.source) {χ : M → ℝ} (hχ : χ p = 1)
    {K : ℝ → ℝ} {C T : ℝ} (hT : 0 < T)
    (hbound : ∀ t ∈ Ioc 0 T, |K t - cutoffHeatParametrix g B χ 1 t p| ≤ C * t) :
    Tendsto (fun t => K t - 1 / (4 * Real.pi * t)) (𝓝[>] 0)
      (𝓝 (Geometry.Curvature.metricScalarAt g p / (24 * Real.pi))) :=by
  have herr : Tendsto (fun t : ℝ => K t - cutoffHeatParametrix g B χ 1 t p)
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hid.const_mul C
    apply squeeze_zero_norm' ?_ htend
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    simpa only [Real.norm_eq_abs] using hbound t ⟨ht.1, ht.2.le⟩
  have hlim : Tendsto
      (fun t : ℝ => (K t - cutoffHeatParametrix g B χ 1 t p) +
        Geometry.Curvature.metricScalarAt g p / (24 * Real.pi))
      (𝓝[>] 0) (𝓝 (Geometry.Curvature.metricScalarAt g p / (24 * Real.pi))) := by
    simpa only [zero_add] using
      herr.add (tendsto_const_nhds (x := Geometry.Curvature.metricScalarAt g p / (24 * Real.pi)))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : cutoffHeatParametrix g B χ 1 t p - 1 / (4 * Real.pi * t) =
      Geometry.Curvature.metricScalarAt g p / (24 * Real.pi) :=
    cutoffHeatParametrix_one_centre_sub_of_finrank_eq_two hn B hB hχ (ne_of_gt ht)
  rw [← he, sub_add_sub_cancel]

theorem heatKernel_diagonal_sub_leading_tendsto_of_parametrix_error [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (hn : Module.finrank ℝ E = 2) (B : ExponentialInverseBranch g hEnorm p)
    (hB : (0 : E) ∈ B.hom.source) {χ : M → ℝ} (hχ : χ p = 1)
    {C T : ℝ} (hT : 0 < T)
    (hbound : ∀ t ∈ Ioc 0 T,
      |Heat.Kernel.heatKernel g t p p - cutoffHeatParametrix g B χ 1 t p| ≤ C * t) :
    Tendsto (fun t => Heat.Kernel.heatKernel g t p p - 1 / (4 * Real.pi * t)) (𝓝[>] 0)
      (𝓝 (Geometry.Curvature.metricScalarAt g p / (24 * Real.pi))) :=
  tendsto_sub_cutoffHeatParametrix_of_error_le_mul hn B hB hχ hT hbound

end DifferentialGeometry.Analysis.Heat.Parametrix

namespace DifferentialGeometry.Analysis.Heat.Parametrix

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent (IsMetricNorm)
open DifferentialGeometry.Geometry.Exponential.GaussLemma (expMapC2Radius)
open DifferentialGeometry.Geometry.Exponential.Inverse.Branch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [CompactSpace M]
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space (TangentBundle I M)] in
theorem heatKernel_diagonal_sub_leading_tendsto_of_finrank_eq_two
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : Module.finrank ℝ E = 2) (p : M) :
    Tendsto (fun t => Heat.Kernel.heatKernel g t p p - 1 / (4 * Real.pi * t)) (𝓝[>] 0)
      (𝓝 (Geometry.Curvature.metricScalarAt g p / (24 * Real.pi))) := by
  obtain ⟨_B, _hB⟩ := DifferentialGeometry.Geometry.Exponential.Inverse.exists_exponentialInverseBranch_zero_mem g hEnorm p
  obtain ⟨U, _hU, hpU, C, _hC, hbound⟩ :=
    exists_heatKernel_diagonal_sub_leading_local_bound (I := I) (M := M) g hn 1 p
  have hzero :
      Tendsto
        (fun t : ℝ =>
          Heat.Kernel.heatKernel g t p p - 1 / (4 * Real.pi * t) -
            Geometry.Curvature.metricScalarAt g p / (24 * Real.pi))
        (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ => C * t) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hb := hbound t ⟨ht.1, ht.2.le⟩ p hpU
      calc
        ‖Heat.Kernel.heatKernel g t p p - 1 / (4 * Real.pi * t) -
            Geometry.Curvature.metricScalarAt g p / (24 * Real.pi)‖ =
            |Heat.Kernel.heatKernel g t p p - 1 / (4 * Real.pi * t) -
              Geometry.Curvature.metricScalarAt g p / (24 * Real.pi)| :=
          Real.norm_eq_abs _
        _ ≤ t * C := hb
        _ = C * t := by ring
    · have htend : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using htend.const_mul C
  have h := hzero.add (tendsto_const_nhds
    (x := Geometry.Curvature.metricScalarAt g p / (24 * Real.pi)))
  simpa only [sub_add_cancel, zero_add] using h

end DifferentialGeometry.Analysis.Heat.Parametrix
