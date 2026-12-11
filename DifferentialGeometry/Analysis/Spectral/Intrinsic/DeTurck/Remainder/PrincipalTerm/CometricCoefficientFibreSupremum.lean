module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.SobolevBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.AffinePointwiseNormIntegral
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.PrincipalCometricStability

public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply riemannianFiberNormSq_eq_sum_componentRS_sq)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent fiberNormSqComponent_add fiberNormSqComponent_smul riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_nonneg tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right tensorPointwiseNorm)

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Operator.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

section

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma riemannianFiberNormSq_deTurckPrincipalCometricCoeff_sub_le
    (g₀ ga gb : SmoothRiemannianMetric I M)
    (ha hb : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie_a : ∀ (y : M) (v w : TangentSpace I y),
      ga.inner y v w = g₀.inner y v w + ha y v w)
    (htie_b : ∀ (y : M) (v w : TangentSpace I y),
      gb.inner y v w = g₀.inner y v w + hb y v w)
    {δa δb δab : ℝ} (hδa_lt : δa < 1)
    (hδa : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ ha δa)
    (hδb_lt : δb < 1) (hδb_nn : 0 ≤ δb)
    (hδb : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ hb δb)
    (hδab_nn : 0 ≤ δab)
    (hδab : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (fun y => ha y - hb y) δab)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ ga
          - Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ gb).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * (δab / ((1 - δa) * (1 - δb))) ^ 2 := by
  exact DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.riemannianFiberNormSq_deTurckPrincipalCometricCoeff_sub_le
    (I := I) (M := M) g₀ ga gb ha hb htie_a htie_b hδa_lt hδa hδb_lt hδb_nn hδb
    hδab_nn hδab x

omit [NeZero (Module.finrank ℝ E)] in
set_option backward.isDefEq.respectTransparency false in
private lemma combinedTrace42Model_apply
    (L : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E →L[ℝ] E)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E) (m : Fin 2 → E) :
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciPrincipalCoefficientDoubleTraceModel (E := E) L D m =
      (1 / 2 : ℝ) *
        (modelDoubleTrace (E := E) 2 L
            (ContinuousMultilinearMap.domDomCongr Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm D) m
          + modelDoubleTrace (E := E) 2 L
            (ContinuousMultilinearMap.domDomCongr Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm D)
              (fun j : Fin 2 => m ((Equiv.swap (0 : Fin 2) 1) j))
          - modelDoubleTrace (E := E) 2 L D m) := by
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciPrincipalCoefficientDoubleTraceModel, smul_apply,
    smul_apply, smul_eq_mul]
  congr 1

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem reindexCoefficientInputSlots_map_sub (g₀ : SmoothRiemannianMetric I M)
    (A B : SmoothCcTensor g₀ 4 2) (ρ : Equiv.Perm (Fin 4)) :
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 (A - B) ρ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 A ρ -
        reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 B ρ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    reindexCoefficientInputSlots_toSection, reindexCoefficientInputSlots_toSection, reindexCoefficientInputSlots_toSection,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  apply ContinuousLinearMap.ext
  intro D
  rw [sub_apply, reindexCoefficientInputSlotsFiber_apply, reindexCoefficientInputSlotsFiber_apply,
    reindexCoefficientInputSlotsFiber_apply, sub_apply]

set_option backward.isDefEq.respectTransparency false in
private lemma metricPerturbationPath_ratio_le (t δ : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ_lt : δ < 1) :
    t * δ / (1 - t * δ) ≤ t * (δ / (1 - δ)) := by
  have h1δ : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ_lt
  have htδ_le : t * δ ≤ δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 hδ0
  calc
    t * δ / (1 - t * δ) ≤ t * δ / (1 - δ) :=
      div_le_div_of_nonneg_left (mul_nonneg ht0 hδ0) h1δ (sub_le_sub_left htδ_le 1)
    _ = t * (δ / (1 - δ)) := by ring

set_option backward.isDefEq.respectTransparency false in
private lemma metricPerturbationPath_cometric_difference_ratio_le (t δ : ℝ)
    (ht1 : t ≤ 1) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) :
    (1 - t) * δ / ((1 - t * δ) * (1 - δ)) ≤
      (3 / 2) * ((1 - t) * (δ / (1 - δ))) := by
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have h1δ : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ_lt
  have htδ_le : t * δ ≤ δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 hδ0
  have h1tδ : (0 : ℝ) < 1 - t * δ := sub_pos.mpr (lt_of_le_of_lt htδ_le hδ_lt)
  have hden : (2 / 3 : ℝ) ≤ 1 - t * δ := by
    linarith [le_trans htδ_le hδ_le]
  have hinv : 1 / (1 - t * δ) ≤ (3 / 2 : ℝ) := by
    rw [div_le_iff₀ h1tδ]
    calc
      (1 : ℝ) = (3 / 2) * (2 / 3) := by norm_num
      _ ≤ (3 / 2) * (1 - t * δ) :=
        mul_le_mul_of_nonneg_left hden (by norm_num)
  have hA : 0 ≤ (1 - t) * (δ / (1 - δ)) :=
    mul_nonneg (sub_nonneg.mpr ht1) (div_nonneg hδ0 (le_of_lt h1δ))
  calc
    (1 - t) * δ / ((1 - t * δ) * (1 - δ)) =
        ((1 - t) * (δ / (1 - δ))) * (1 / (1 - t * δ)) := by
          field_simp
    _ ≤ ((1 - t) * (δ / (1 - δ))) * (3 / 2) :=
      mul_le_mul_of_nonneg_left hinv hA
    _ = (3 / 2) * ((1 - t) * (δ / (1 - δ))) := by ring

omit [SigmaCompactSpace M] [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
private theorem deTurckPhiTotPath_integrand_fibreSupremum_le
    (g₀ : SmoothRiemannianMetric I M) (T₀ : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ) (hδ_lt : δ < 1)
    (h1δ : (0 : ℝ) < 1 - δ)
    (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T₀) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (g₁ : SmoothRiemannianMetric I M)
    (hg₁_def : g₁ = tensorSectionRealizeMetric (I := I) g₀ T₀
      (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT)
    (C1 Δ1 : SmoothCcTensor g₀ 4 2)
    (hC1_def : C1 = deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)
    (hΔ1_def : Δ1 = Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
    (Φ : ℝ → SmoothCcTensor g₀ 4 2)
    (hΦ_def : Φ = fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) hδT hδZ s))
    (x : M) (Cx : DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)
    (hCx_def : Cx = DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (C1.toSection x)
      + DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Δ1.toSection x))
    (fC κ : ℝ) (hfC_nn : 0 ≤ fC)
    (hκ_def : κ = δ / (1 - δ))
    (htpn_val : ∀ W : SmoothCcTensor g₀ 4 2,
      tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (W.toSection x)) =
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (W.toSection x)))
    (htpn_neg : ∀ m : DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E,
      tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x (-m) =
        tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x m)
    (hsqrt_n3 : ∀ r : ℝ, 0 ≤ r →
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3 * r ^ 2) = fC * r)
    (hIccS : Set.Icc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x) - Cx) ≤
        fC * κ * (4 * t + (3 / 2) * (1 - t)) := by
  intro t ht
  have hsub : ∀ a b : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x,
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (a - b) =
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel a -
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel b :=
    fun a b => (tensorRSSpaceContinuousLinearEquiv (I := I) 4 2 x).map_sub a b
  have ht0 : (0 : ℝ) ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  let g_t : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) hδT hδZ t
  have hg_t_def : g_t =
      metricPerturbationPath (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) hδT hδZ t := rfl
  let Δt : SmoothCcTensor g₀ 4 2 :=
    Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g_t
  have hΔt_def : Δt = Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g_t := rfl
  clear_value Δt
  have htδ_nn : (0 : ℝ) ≤ t * δ := mul_nonneg ht0 hδ0
  have htδ_le : t * δ ≤ δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 hδ0
  have htδ_lt : t * δ < 1 := lt_of_le_of_lt htδ_le hδ_lt
  have h1tδ : (0 : ℝ) < 1 - t * δ := sub_pos.mpr htδ_lt
  have htie_t : ∀ (y : M) (v w : TangentSpace I y),
      g_t.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm (I := I) g₀
          (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t) y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2)
      hδT hδZ (hIccS ht) y v w
  clear_value g_t
  have hcp : convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t
      = t • T₀ := by
    rw [show convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t =
        (1 - t) • (0 : SmoothCcTensor g₀ 0 2) + t • T₀ from rfl, smul_zero, zero_add]
  have hbilin_cp : ∀ (y : M) (v w : TangentSpace I y),
      ccTensorBilinSymm (I := I) g₀
        (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t) y v w =
        t * ccTensorBilinSymm (I := I) g₀ T₀ y v w := by
    intro y v w
    rw [hcp, Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_smul]
  have hδa : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀
        (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t)) (t * δ) := by
    intro y v w
    rw [hbilin_cp y v w, abs_mul, abs_of_nonneg ht0]
    have hbase := hδT y v w
    have hs1 : (0 : ℝ) ≤ Real.sqrt (g₀.inner y v v) := Real.sqrt_nonneg _
    have hs2 : (0 : ℝ) ≤ Real.sqrt (g₀.inner y w w) := Real.sqrt_nonneg _
    calc t * |ccTensorBilinSymm (I := I) g₀ T₀ y v w|
        ≤ t * (δ * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w)) :=
          mul_le_mul_of_nonneg_left hbase ht0
      _ = t * δ * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w) := by ring
  have hδab : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (fun y => ccTensorBilinSymm (I := I) g₀
          (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t) y
        - ccTensorBilinSymm (I := I) g₀ T₀ y) ((1 - t) * δ) := by
    intro y v w
    beta_reduce
    have hval : (ccTensorBilinSymm (I := I) g₀
        (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t) y
        - ccTensorBilinSymm (I := I) g₀ T₀ y) v w =
        ccTensorBilinSymm (I := I) g₀
          (convexPerturbation (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) t) y v w
          - ccTensorBilinSymm (I := I) g₀ T₀ y v w := rfl
    rw [hval, hbilin_cp y v w]
    have hfact : t * (ccTensorBilinSymm (I := I) g₀ T₀ y v w)
        - ccTensorBilinSymm (I := I) g₀ T₀ y v w =
        (t - 1) * (ccTensorBilinSymm (I := I) g₀ T₀ y v w) := by ring
    rw [hfact, abs_mul, abs_of_nonpos (sub_nonpos.mpr ht1)]
    have hbase := hδT y v w
    have habs_nn : (0 : ℝ) ≤ |ccTensorBilinSymm (I := I) g₀ T₀ y v w| := abs_nonneg _
    calc -(t - 1) * |ccTensorBilinSymm (I := I) g₀ T₀ y v w|
        = (1 - t) * |ccTensorBilinSymm (I := I) g₀ T₀ y v w| := by ring
      _ ≤ (1 - t) * (δ * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w)) :=
          mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr ht1)
      _ = (1 - t) * δ * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w) := by ring
  have htie_1 : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T₀ y v w := by
    intro y v w
    rw [hg₁_def]
    exact tensorSectionRealizeMetric_inner (I := I) g₀ T₀
      (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) hδT y v w
  have hΔt_riemannianFiberNormSq : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Δt.toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * (t * δ / (1 - t * δ)) ^ 2 := by
    rw [hΔt_def]
    exact Intrinsic.DeTurck.PrincipalCometric.riemannianFiberNormSq_deTurckPrincipalCometricCoeff_le (I := I) (M := M)
      g₀ g_t _ htie_t htδ_lt htδ_nn hδa x
  have hΔt_sqrt : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
      (Δt.toSection x)) ≤ fC * (t * δ / (1 - t * δ)) := by
    refine le_trans (Real.sqrt_le_sqrt hΔt_riemannianFiberNormSq) ?_
    rw [hsqrt_n3 _ (div_nonneg htδ_nn (le_of_lt h1tδ))]
  have hdev_riemannianFiberNormSq : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
      ((Δt - Δ1).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        ((1 - t) * δ / ((1 - t * δ) * (1 - δ))) ^ 2 := by
    rw [hΔt_def, hΔ1_def]
    exact riemannianFiberNormSq_deTurckPrincipalCometricCoeff_sub_le (I := I) (M := M) g₀ g_t g₁ _ _
      htie_t htie_1 htδ_lt hδa hδ_lt hδ0 hδT
      (mul_nonneg (sub_nonneg.mpr ht1) hδ0) hδab x
  have hdev_sqrt : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
      ((Δt - Δ1).toSection x)) ≤
      fC * ((1 - t) * δ / ((1 - t * δ) * (1 - δ))) := by
    refine le_trans (Real.sqrt_le_sqrt hdev_riemannianFiberNormSq) ?_
    rw [hsqrt_n3 _ (div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hδ0)
      (le_of_lt (mul_pos h1tδ h1δ)))]
  have hdec_t := deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g₀ g_t
  have hdec_0 := deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g₀ g₀
  let ρA : Equiv.Perm (Fin 4) := Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermA
  have hρA_def : ρA = Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermA := rfl
  let ρAT : Equiv.Perm (Fin 4) := Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose
  have hρAT_def : ρAT = Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose := rfl
  let A1 : SmoothCcTensor g₀ 4 2 := reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
    (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 Δt Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm) ρA
  have hA1_def : A1 = reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 Δt Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm) ρA := rfl
  let A2 : SmoothCcTensor g₀ 4 2 := reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
    (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 Δt Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm) ρAT
  have hA2_def : A2 = reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 Δt Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm) ρAT := rfl
  let R1 : SmoothCcTensor g₀ 4 2 := reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 Δt
    Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm
  have hR1_def : R1 = reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 Δt
      Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm := rfl
  let R2 : SmoothCcTensor g₀ 4 2 := reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
    (rsDomDomCongrSection (I := I) (M := M) g₀ 4 2 (Equiv.swap (0 : Fin 2) 1) Δt)
    Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm
  have hR2_def : R2 = reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
      (rsDomDomCongrSection (I := I) (M := M) g₀ 4 2 (Equiv.swap (0 : Fin 2) 1) Δt)
      Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm := rfl
  clear_value A1 A2 R1 R2
  have hXX : (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g_t
        + Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g_t)
      - (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀
        + Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀) = R1 + R2 - Δt := by
    have h691 := Intrinsic.DeTurck.PrincipalCometric.ricciDeTurckPrincipalCoefficient_sub_add_self_eq_reindex_sum
      (I := I) (M := M) g₀ g_t
    calc (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g_t
          + Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g_t)
        - (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀
          + Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)
        = (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g_t
            - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)
          + (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g_t
            - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀) := by abel
      _ = R1 + R2 - Δt := by rw [h691, hR1_def, hR2_def, hΔt_def]
  have hΨ : Φ t - C1 - Δ1 = A1 + A2 - R1 - R2 + (Δt - Δ1) := by
    have h327 := traceHessianCoeff_sub_eq_reindex_deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g_t
    calc Φ t - C1 - Δ1
        = (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
              (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g_t) ρA
            - reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
              (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₀) ρA)
          + (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
              (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g_t) ρAT
            - reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
              (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₀) ρAT)
          - ((Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g_t
              + Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g_t)
            - (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀
              + Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀))
          - Δ1 := by
          rw [hΦ_def]
          beta_reduce
          rw [show deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) hδT hδZ t) =
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g_t from by rw [hg_t_def]]
          rw [hdec_t, hC1_def, hdec_0, hρA_def, hρAT_def]
          abel
      _ = (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
            (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g_t
              - Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₀) ρA)
          + (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
            (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g_t
              - Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₀) ρAT)
          - (R1 + R2 - Δt) - Δ1 := by
          rw [reindexCoefficientInputSlots_map_sub (I := I) (M := M) g₀ _ _ ρA,
            reindexCoefficientInputSlots_map_sub (I := I) (M := M) g₀ _ _ ρAT, hXX]
      _ = A1 + A2 - R1 - R2 + (Δt - Δ1) := by
          rw [h327, ← hΔt_def, hA1_def, hA2_def]
          abel
  have hΨsec : ((Φ t - C1 - Δ1).toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x) =
      A1.toSection x + A2.toSection x - R1.toSection x - R2.toSection x
        + (Δt - Δ1).toSection x := by
    rw [hΨ]
    rfl
  have hΨmodel : DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x) - Cx =
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t - C1 - Δ1).toSection x) := by
    change DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x) - Cx =
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel
        ((Φ t).toSection x - C1.toSection x - Δ1.toSection x)
    rw [hsub, hsub, hCx_def, sub_sub]
  have hexA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (A1.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Δt.toSection x) := by
    rw [hA1_def]
    rw [reindexCoefficientInputSlots_toSection]
    rw
      [Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
      (I := I) (M := M) g₀ 4 2 x ρA _]
    rw [reindexCoefficientInputSlots_toSection]
    exact
      Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
      (I := I) (M := M) g₀ 4 2 x Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm _
  have hexA2 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (A2.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Δt.toSection x) := by
    rw [hA2_def]
    rw [reindexCoefficientInputSlots_toSection]
    rw
      [Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
      (I := I) (M := M) g₀ 4 2 x ρAT _]
    rw [reindexCoefficientInputSlots_toSection]
    exact
      Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
      (I := I) (M := M) g₀ 4 2 x Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm _
  have hexR1 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (R1.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Δt.toSection x) := by
    rw [hR1_def, reindexCoefficientInputSlots_toSection]
    exact
      Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
      (I := I) (M := M) g₀ 4 2 x Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm _
  have hexR2 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (R2.toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Δt.toSection x) := by
    have h20 := riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ 4 2
      Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm (Equiv.swap (0 : Fin 2) 1) Δt 0 x
    rw [hR2_def]
    simpa only [CovariantGradient.iteratedCovGrad_zero] using h20
  have htpn_piece : ∀ (W : SmoothCcTensor g₀ 4 2),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (W.toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Δt.toSection x) →
      tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (W.toSection x)) ≤
        fC * (t * δ / (1 - t * δ)) := by
    intro W hW
    rw [htpn_val W, hW]
    exact hΔt_sqrt
  have htpn_sub_le : ∀ u v : DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E,
      tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x (u - v) ≤
        tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x u
          + tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x v := by
    intro u v
    rw [sub_eq_add_neg]
    refine le_trans (Tensor.CovGrad.Parametric.tensorPointwiseNorm_add_le (I := I) (M := M) g₀ 4 2 x u (-v)) ?_
    rw [htpn_neg v]
  have htri : tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t - C1 - Δ1).toSection x)) ≤
      4 * (fC * (t * δ / (1 - t * δ)))
        + fC * ((1 - t) * δ / ((1 - t * δ) * (1 - δ))) := by
    rw [hΨsec]
    rw [DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel_add, hsub,
      hsub, DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel_add]
    have t4 := Tensor.CovGrad.Parametric.tensorPointwiseNorm_add_le (I := I) (M := M) g₀ 4 2 x
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (A1.toSection x)
        + DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (A2.toSection x)
        - DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (R1.toSection x)
        - DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (R2.toSection x))
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Δt - Δ1).toSection x))
    have t3 := htpn_sub_le
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (A1.toSection x)
        + DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (A2.toSection x)
        - DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (R1.toSection x))
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (R2.toSection x))
    have t2 := htpn_sub_le
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (A1.toSection x)
        + DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (A2.toSection x))
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (R1.toSection x))
    have t1 := Tensor.CovGrad.Parametric.tensorPointwiseNorm_add_le (I := I) (M := M) g₀ 4 2 x
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (A1.toSection x))
      (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (A2.toSection x))
    have b1 := htpn_piece A1 hexA1
    have b2 := htpn_piece A2 hexA2
    have b3 := htpn_piece R1 hexR1
    have b4 := htpn_piece R2 hexR2
    have b5 : tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Δt - Δ1).toSection x)) ≤
        fC * ((1 - t) * δ / ((1 - t * δ) * (1 - δ))) := by
      rw [htpn_val (Δt - Δ1)]
      exact hdev_sqrt
    linarith only [t1, t2, t3, t4, b1, b2, b3, b4, b5]
  have hrate1 : t * δ / (1 - t * δ) ≤ t * κ := by
    rw [hκ_def]
    exact metricPerturbationPath_ratio_le t δ ht0 ht1 hδ0 hδ_lt
  have hrate2 : (1 - t) * δ / ((1 - t * δ) * (1 - δ)) ≤ (3 / 2) * ((1 - t) * κ) := by
    rw [hκ_def]
    exact metricPerturbationPath_cometric_difference_ratio_le t δ ht1 hδ0 hδ_le
  calc tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x) - Cx)
      = tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t - C1 - Δ1).toSection x)) := by
        rw [hΨmodel]
    _ ≤ 4 * (fC * (t * δ / (1 - t * δ)))
        + fC * ((1 - t) * δ / ((1 - t * δ) * (1 - δ))) := htri
    _ ≤ 4 * (fC * (t * κ)) + fC * ((3 / 2) * ((1 - t) * κ)) := by
        have e1 : fC * (t * δ / (1 - t * δ)) ≤ fC * (t * κ) :=
          mul_le_mul_of_nonneg_left hrate1 hfC_nn
        have e2 : fC * ((1 - t) * δ / ((1 - t * δ) * (1 - δ))) ≤
            fC * ((3 / 2) * ((1 - t) * κ)) :=
          mul_le_mul_of_nonneg_left hrate2 hfC_nn
        exact add_le_add (mul_le_mul_of_nonneg_left e1 (by norm_num)) e2
    _ = fC * κ * (4 * t + (3 / 2) * (1 - t)) := by ring

set_option backward.isDefEq.respectTransparency false in
theorem exists_deTurckPhiTotPathIntegral_sub_background_sub_principalCometricCoeff_fibreSup_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {δ : ℝ} (hδ_le : δ ≤ 1 / 3)
    (hδ_fibre : ∀ (T₀ : SmoothCcTensor g₀ 0 2),
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀ →
      DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T₀) δ) :
    ∃ εCD : ℝ, 0 ≤ εCD ∧
      (0 ≤ δ → εCD ≤ 3 * deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ))) ∧
      ∀ (T₀ : SmoothCcTensor g₀ 0 2),
        (∀ (x : M) (v w : TangentSpace I x),
          Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T₀ x v w = Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T₀ x w
            v) →
        ∀ (hball : ‖smoothCcToTensorHs (I := I) (M := M) g₀ ((a : ℝ) + 2) T₀‖ ≤ R₀),
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ (2 + 2) 2 x
            ((deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T₀
                  (0 : SmoothCcTensor g₀ 0 2)
                  (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) (hδ_fibre T₀ hball)
                  (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
                  (hδ_fibre (0 : SmoothCcTensor g₀ 0 2)
                    (by
                      rw [show (0 : SmoothCcTensor g₀ 0 2) = (0 : ℝ) • (0 : SmoothCcTensor g₀ 0 2)
                          from (zero_smul _ _).symm, smoothCcToTensorHs_smul,
                        tensorHs_norm_smul]
                      simpa using hR₀)) -
                deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀ -
                Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀
                  (tensorSectionRealizeMetric (I := I) g₀ T₀
                    (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
                    (hδ_fibre T₀ hball))).toSection x) ≤ εCD ^ 2 := by
  classical
  have hfC_nn : (0 : ℝ) ≤ deTurckTermFibreConst (Module.finrank ℝ E) :=
    de_turck_term_fibre_const_nonneg _
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have h1δ : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ_lt
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨0, le_refl 0, fun hδ0' => ?_, fun T₀ hTsymm hball x => (hM.false x).elim⟩
    have hκ_nn : (0 : ℝ) ≤ δ / (1 - δ) := div_nonneg hδ0' (le_of_lt h1δ)
    exact mul_nonneg (mul_nonneg (by norm_num) hfC_nn) hκ_nn
  · have hδ0 : 0 ≤ δ :=
      delta_nonneg_of_ball_gFibreOpBound (I := I) (M := M) g₀ a hR₀ hδ_fibre
    have hκ_nn : (0 : ℝ) ≤ δ / (1 - δ) := div_nonneg hδ0 (le_of_lt h1δ)
    refine ⟨(11 / 4 : ℝ) * deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ)),
      mul_nonneg (mul_nonneg (by norm_num) hfC_nn) hκ_nn,
      fun _ => by
        calc
          (11 / 4 : ℝ) * deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ)) =
              (11 / 4 : ℝ) * (deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ))) := by ring
          _ ≤ 3 * (deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ))) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hfC_nn hκ_nn)
          _ = 3 * deTurckTermFibreConst (Module.finrank ℝ E) * (δ / (1 - δ)) := by ring,
      ?_⟩
    intro T₀ hTsymm hball x
    have hsub : ∀ a b : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x,
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (a - b) =
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel a -
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel b :=
      fun a b => (tensorRSSpaceContinuousLinearEquiv (I := I) 4 2 x).map_sub a b
    set fC : ℝ := deTurckTermFibreConst (Module.finrank ℝ E) with hfC_def
    have hfC_sqrt : fC = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) := rfl
    set κ : ℝ := δ / (1 - δ) with hκ_def
    have hδT := hδ_fibre T₀ hball
    have hδZ := hδ_fibre (0 : SmoothCcTensor g₀ 0 2)
      (by
        rw [show (0 : SmoothCcTensor g₀ 0 2) = (0 : ℝ) • (0 : SmoothCcTensor g₀ 0 2)
            from (zero_smul _ _).symm, smoothCcToTensorHs_smul, tensorHs_norm_smul]
        simpa using hR₀)
    set g₁ : SmoothRiemannianMetric I M := tensorSectionRealizeMetric (I := I) g₀ T₀
      (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) (hδ_fibre T₀ hball) with hg₁_def
    set P : SmoothCcTensor g₀ 4 2 := deTurckPhiTotPathIntegral (I := I) (M := M) g₀ T₀
      (0 : SmoothCcTensor g₀ 0 2)
      (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1)) (hδ_fibre T₀ hball)
      (lt_of_le_of_lt hδ_le (by norm_num : (1 : ℝ) / 3 < 1))
      (hδ_fibre (0 : SmoothCcTensor g₀ 0 2)
        (by
          rw [show (0 : SmoothCcTensor g₀ 0 2) = (0 : ℝ) • (0 : SmoothCcTensor g₀ 0 2)
              from (zero_smul _ _).symm, smoothCcToTensorHs_smul, tensorHs_norm_smul]
          simpa using hR₀)) with hP_def
    set C1 : SmoothCcTensor g₀ 4 2 := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀
      with hC1_def
    set Δ1 : SmoothCcTensor g₀ 4 2 := Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁
      with hΔ1_def
    set Φ : ℝ → SmoothCcTensor g₀ 4 2 := fun s =>
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T₀ (0 : SmoothCcTensor g₀ 0 2) hδT hδZ s) with hΦ_def
    have hjoint : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 4 Φ
        (δ := δ) (δ' := δ) :=
      deTurckMetricPrincipalDefectTotal_metricPerturbationPath_jointSmooth (I := I) (M := M) g₀ T₀
        (0 : SmoothCcTensor g₀ 0 2) hδT hδZ
    have hSIu : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ) (δ' := δ) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
    have hIccS : Set.Icc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
    have hjointC : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I z) p.1
          ((Φ p.2).toSection p.1))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
      have h := hjoint
      rw [Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness] at h
      exact h
    have hslice : ContinuousOn (fun t : ℝ =>
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x))
        (metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
      DifferentialGeometry.jointContMDiff_toModel_continuous_slice
        (I := I) g₀ 4 2 Φ (metricPerturbationPathDomain (δ := δ) (δ' := δ)) hjointC x
    have hcontIcc : ContinuousOn (fun t : ℝ =>
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x)) (Set.Icc (0 : ℝ) 1) :=
      hslice.mono hIccS
    set Cx : DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E :=
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (C1.toSection x)
        + DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (Δ1.toSection x) with hCx_def
    have hsecPD : ((P - C1 - Δ1).toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x) =
        P.toSection x - C1.toSection x - Δ1.toSection x := by
      rw [show ((P - C1 - Δ1).toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x) =
          (P - C1).toSection x - Δ1.toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
      rw [show ((P - C1).toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x) =
          P.toSection x - C1.toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
    have hint_fPhi : IntervalIntegrable (fun t : ℝ =>
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x))
        MeasureTheory.volume 0 1 :=
      (hslice.mono hSIu).intervalIntegrable
    have hDmodel : DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((P - C1 - Δ1).toSection x) =
        ∫ t in (0 : ℝ)..1,
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x) - Cx) := by
      rw [hsecPD, hsub, hsub]
      rw [show DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (P.toSection x) =
          ∫ t in (0 : ℝ)..1, DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x) from by
        rw [hP_def]
        unfold deTurckPhiTotPathIntegral
        rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.pathIntegralCoeffField_toModel]]
      rw [intervalIntegral.integral_sub hint_fPhi intervalIntegrable_const,
        intervalIntegral.integral_const, hCx_def]
      norm_num
      abel
    clear_value P C1 Δ1 g₁ Φ Cx
    have htpn_val : ∀ (W : SmoothCcTensor g₀ 4 2),
        tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
            (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel (W.toSection x)) =
          Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (W.toSection x)) := by
      intro W
      rw [riemannianFiberNormSq_eq_tensorInnerPointwise]
      rfl
    have htpn_neg : ∀ m : DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E,
        tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x (-m) =
          tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x m := by
      intro m
      unfold tensorPointwiseNorm
      rw [show (-m : DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E) = (-1 : ℝ) • m from
        (neg_one_smul ℝ m).symm, tensorInnerPointwise_smul_left,
        tensorInnerPointwise_smul_right]
      norm_num
    have hsqrt_n3 : ∀ r : ℝ, 0 ≤ r →
        Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3 * r ^ 2) = fC * r := by
      intro r hr
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr, hfC_sqrt]
    have hsup :=
      deTurckPhiTotPath_integrand_fibreSupremum_le (I := I) (M := M) g₀ T₀
        hδ_le hδ0 hδ_lt h1δ hδT hδZ g₁ hg₁_def C1 Δ1 hC1_def hΔ1_def
        Φ hΦ_def x Cx hCx_def fC κ hfC_nn hκ_def htpn_val htpn_neg hsqrt_n3 hIccS
    have hriemannianFiberNormSq_tpn : riemannianFiberNormSq (I := I) (M := M) g₀ (2 + 2) 2 x
        ((P - C1 - Δ1).toSection x) =
        tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
          (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((P - C1 - Δ1).toSection x)) ^ 2 := by
      rw [riemannianFiberNormSq_eq_tensorInnerPointwise]
      unfold tensorPointwiseNorm
      rw [Real.sq_sqrt (tensorInnerPointwise_nonneg (I := I) (M := M) g₀ 4 2 x _)]
    rw [hriemannianFiberNormSq_tpn, hDmodel]
    calc
      tensorPointwiseNorm (I := I) (M := M) g₀ 4 2 x
          (∫ t in (0 : ℝ)..1,
            (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x) - Cx)) ^ 2
        ≤ ((fC * κ) * (((4 : ℝ) + 3 / 2) / 2)) ^ 2 :=
          Tensor.CovGrad.Parametric.tensorPointwiseNorm_intervalIntegral_sq_le_of_affine_bound
            (I := I) (M := M) g₀ 4 2 x
            (fun t => DifferentialGeometry.Geometry.TensorField.TensorRSSpace.toModel ((Φ t).toSection x) - Cx)
            (fC * κ) 4 (3 / 2) (hcontIcc.sub continuousOn_const) hsup
      _ = ((11 / 4 : ℝ) * fC * κ) ^ 2 := by ring
      _ = ((11 / 4 : ℝ) * deTurckTermFibreConst (Module.finrank ℝ E) *
            (δ / (1 - δ))) ^ 2 := by rw [hfC_def, hκ_def]

end

end Spectral
end Analysis
end DifferentialGeometry

end
