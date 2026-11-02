import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.Norm
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.OperatorNorm
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Localization
import DifferentialGeometry.Analysis.Integration.Measure.Chart.TensorPullback
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.Completeness
import DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.CompletenessLp
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.JinvContinuity
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerPointwiseUpperBound
import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.CovNormBound
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.ChartTwistBound
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.SlotBound
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.Laplacian.TensorConnLaplacian
import DifferentialGeometry.Geometry.Connection.Laplacian.TensorConnLaplacianChart
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Uniqueness
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open MeasureTheory
open scoped Manifold Topology ContDiff BigOperators ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def chartSobolevRawNormPou
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    ℝ≥0∞ :=
  ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
    ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
      ENNReal.ofReal
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) *
        ENNReal.ofReal
          (tensorTrivProjPushedNormSq (I := I) (M := M) r s α
            (fun b : M =>
              rawTensorConnLap (I := I) g r s
                (fun z : M => T.toSection z) b)
            y)
      ∂(volume : Measure EuclN)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartSobolevRawNormPou_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    chartSobolevRawNormPou (I := I) (M := M) g r s T =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) *
            ENNReal.ofReal
              (tensorTrivProjPushedNormSq (I := I) (M := M) r s α
                (fun b : M =>
                  rawTensorConnLap (I := I) g r s
                    (fun z : M => T.toSection z) b)
                y)
          ∂(volume : Measure EuclN) := rfl

variable (I M) in
private noncomputable def chartAtlasPOU_tsupp_nonempty
    (α : M) : Prop :=
  (tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty

variable (I M) in
noncomputable def chartDensitySupPou
    (g : SmoothRiemannianMetric I M) (α : M) : ℝ :=
  open Classical in
  if h : chartAtlasPOU_tsupp_nonempty (I := I) (M := M) α then
    (exists_sup_chartDensity_on_pou_tsupport_image (I := I) (M := M)
      g α h).choose
  else 0

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
lemma chartDensitySupPou_nonneg
    (g : SmoothRiemannianMetric I M) (α : M) :
    0 ≤ chartDensitySupPou (I := I) (M := M) g α := by
  classical
  unfold chartDensitySupPou
  by_cases h : chartAtlasPOU_tsupp_nonempty (I := I) (M := M) α
  · rw [dite_eq_left h]
    exact le_of_lt
      (exists_sup_chartDensity_on_pou_tsupport_image (I := I) (M := M)
        g α h).choose_spec.1
  · rw [dite_eq_right h]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
lemma chartDensitySupPou_le
    (g : SmoothRiemannianMetric I M) (α : M)
    (h_support_ne :
      (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty)
    {y : E}
    (hy_image :
      y ∈ (extChartAt I α) '' (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))) :
    chartDensity g α ((extChartAt I α).symm y) ≤
      chartDensitySupPou (I := I) (M := M) g α := by
  classical
  have h_pred : chartAtlasPOU_tsupp_nonempty (I := I) (M := M) α := h_support_ne
  have h := (exists_sup_chartDensity_on_pou_tsupport_image (I := I) (M := M)
    g α h_support_ne).choose_spec.2 y hy_image
  unfold chartDensitySupPou
  rw [dite_eq_left h_pred]
  convert h using 2

variable (I M) in
noncomputable def chartSobolevRawNormPouBridgeConstant
    (g : SmoothRiemannianMetric I M) : ℝ :=
  ((chartAtlasPOUFinset (I := I) (M := M)).card : ℝ) *
    ((euclideanHaarFactor E : ℝ) *
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        (chartDensitySupPou (I := I) (M := M) g α + 1))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
lemma chartSobolevRawNormPouBridgeConstant_nonneg
    (g : SmoothRiemannianMetric I M) :
    0 ≤ chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g := by
  refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ?_ ?_)
  · exact (euclideanHaarFactor_pos (E := E)).le
  · refine Finset.sum_nonneg ?_
    intro α _
    exact add_nonneg
      (chartDensitySupPou_nonneg (I := I) (M := M) g α) zero_le_one

protected lemma sq_sum_le_card_mul_sum_sq
    {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero] at hs
    subst hs
    simp
  · have h_double_sum : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
      classical
      set S : ℝ := ∑ i ∈ s, f i with hS_def
      set Q : ℝ := ∑ i ∈ s, (f i) ^ 2 with hQ_def
      have h_inner : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
          (s.card : ℝ) * (f i) ^ 2 - 2 * (f i) * S + Q := by
        intro i hi
        have hexp : ∀ j, (f i - f j) ^ 2 =
            (f i) ^ 2 - 2 * (f i) * (f j) + (f j) ^ 2 := by
          intro j; ring
        calc ∑ j ∈ s, (f i - f j) ^ 2
            = ∑ j ∈ s, ((f i) ^ 2 - 2 * (f i) * (f j) + (f j) ^ 2) :=
              Finset.sum_congr rfl (fun j _ => hexp j)
          _ = (∑ _j ∈ s, (f i) ^ 2)
                - (∑ j ∈ s, 2 * (f i) * (f j)) + (∑ j ∈ s, (f j) ^ 2) := by
              rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          _ = (s.card : ℝ) * (f i) ^ 2 - 2 * (f i) * S + Q := by
              rw [Finset.sum_const]
              rw [show (∑ j ∈ s, 2 * (f i) * (f j)) = 2 * (f i) * S from by
                rw [show (fun j => 2 * (f i) * (f j)) =
                  (fun j => (2 * (f i)) * (f j)) from by funext j; ring]
                rw [← Finset.mul_sum, ← hS_def]]
              rw [← hQ_def, nsmul_eq_mul]
      calc ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2
          = ∑ i ∈ s, ((s.card : ℝ) * (f i) ^ 2 - 2 * (f i) * S + Q) :=
            Finset.sum_congr rfl h_inner
        _ = (∑ i ∈ s, (s.card : ℝ) * (f i) ^ 2)
              - (∑ i ∈ s, 2 * (f i) * S) + (∑ i ∈ s, Q) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        _ = (s.card : ℝ) * Q - 2 * S * S + (s.card : ℝ) * Q := by
            rw [show (∑ i ∈ s, (s.card : ℝ) * (f i) ^ 2) =
                (s.card : ℝ) * Q from by
              rw [← Finset.mul_sum, ← hQ_def]]
            rw [show (∑ i ∈ s, 2 * (f i) * S) = 2 * S * S from by
              rw [show (fun i => 2 * (f i) * S) = (fun i => (2 * S) * (f i)) from by
                funext i; ring]
              rw [← Finset.mul_sum, ← hS_def]]
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * ((s.card : ℝ) * Q - S ^ 2) := by ring
    have h_nn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    rw [h_double_sum] at h_nn
    nlinarith

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma normSq_le_card_mul_sum_pou_sq_mul_normSq
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T₀ : Π b : M, TensorRSSpace r s I b) (x : M) :
    (‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2 : ℝ) ≤
      ((chartAtlasPOUFinset (I := I) (M := M)).card : ℝ) *
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
            ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2 := by
  classical
  set v : ℝ := ‖rawTensorConnLap (I := I) g r s T₀ x‖ with hv_def
  set sset : Finset M := chartAtlasPOUFinset (I := I) (M := M) with hs_def
  have h_sum :=
    chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x
  have hv_sq_eq :
      v ^ 2 = (∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 := by
    have heq : ∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v = v := by
      rw [← Finset.sum_mul, h_sum, one_mul]
    rw [heq]
  have hCS :=
    Elliptic.sq_sum_le_card_mul_sum_sq sset (fun α => (chartAtlasPOU I M α : M → ℝ) x * v)
  have h_factor_eq : ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 =
      ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 * v ^ 2 :=
    Finset.sum_congr rfl (fun α _ => mul_pow _ _ 2)
  rw [h_factor_eq] at hCS
  calc (‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2 : ℝ)
      = v ^ 2 := rfl
    _ = (∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 := hv_sq_eq
    _ ≤ (sset.card : ℝ) *
          ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 * v ^ 2 := hCS

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma manifold_lintegral_pou_sq_normSq_eq_chartTarget
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T₀ : Π b : M, TensorRSSpace r s I b)
    (hraw_meas :
      Measurable (fun x : M => ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2))
    (α : M) :
    ∫⁻ x,
        ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
            ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      (euclideanHaarFactor E : ℝ≥0∞) *
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2 *
                ‖rawTensorConnLap (I := I) g r s T₀
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ ^ 2)
          ∂(volume : Measure EuclN) := by
  classical
  set F : M → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
      ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2) with hF_def
  have hρ_cont : Continuous (fun x : M => (chartAtlasPOU I M α : M → ℝ) x) :=
    ((chartAtlasPOU I M α)).contMDiff.continuous
  have hρ_meas : Measurable (fun x : M => (chartAtlasPOU I M α : M → ℝ) x) :=
    hρ_cont.measurable
  have hρ_sq_meas : Measurable (fun x : M => ((chartAtlasPOU I M α : M → ℝ) x) ^ 2) :=
    hρ_meas.pow_const 2
  have hF_meas : Measurable F := by
    rw [hF_def]
    exact ENNReal.measurable_ofReal.comp (hρ_sq_meas.mul hraw_meas)
  have hF_support : ∀ x : M, x ∉ (chartAt H α).source → F x = 0 := by
    intro x hx
    have hρ_zero : (chartAtlasPOU I M α : M → ℝ) x = 0 := by
      have hsub : tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ (chartAt H α).source :=
        chartAtlasPOU_isSubordinate (I := I) (M := M) α
      have hx_notsupp : x ∉ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := fun hc => hx (hsub hc)
      exact image_eq_zero_of_notMem_tsupport hx_notsupp
    change ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
      ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2) = 0
    rw [hρ_zero]
    simp
  rw [show riemannianVolumeMeasure (I := I) (M := M) g =
      riemannianMeasure (I := I) g (chartAtlasPOU I M) from rfl]
  rw [riemannianMeasure_lintegral_eq_chartLocalMeasure_of_supportIn
      (I := I) (M := M) g α hF_meas hF_support]
  rw [chartLocalMeasure_lintegral_eq_chartTargetEuclid
      (I := I) (M := M) g α hF_meas]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma normSq_apply_eq_pushedNormSq
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T₀ : Π b : M, TensorRSSpace r s I b)
    (α : M) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (‖rawTensorConnLap (I := I) g r s T₀
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ ^ 2 : ℝ) =
      tensorTrivProjPushedNormSq (I := I) (M := M) r s α
        (fun b : M => rawTensorConnLap (I := I) g r s T₀ b) y := by
  classical
  rw [tensorTrivProjPushedNormSq_apply_of_mem
      (I := I) (M := M) r s α
      (fun b : M => rawTensorConnLap (I := I) g r s T₀ b) hy]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
lemma chartDensity_mul_chartAtlasPOU_sq_le
    (g : SmoothRiemannianMetric I M) (α : M)
    (h_support_ne :
      (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty)
    {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartDensity g α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
      (((chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) ≤
      (chartDensitySupPou (I := I) (M := M) g α + 1) *
      (((chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) := by
  classical
  set x : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_def
  set ρ : ℝ := (chartAtlasPOU I M α : M → ℝ) x with hρ_def
  set dens : ℝ := chartDensity g α x with hdens_def
  have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hρ_nn : 0 ≤ ρ := (chartAtlasPOU I M).nonneg α x
  have hρ_sq_nn : 0 ≤ ρ ^ 2 := sq_nonneg _
  by_cases hρ_zero : ρ = 0
  · rw [show ρ ^ 2 = 0 from by rw [hρ_zero]; ring]
    simp
  · have hx_support : x ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
      subset_tsupport _ (Function.mem_support.mpr hρ_zero)
    have hy_image : (toEuclidean (E := E)).symm y ∈
        (extChartAt I α) '' (tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) := by
      refine ⟨x, hx_support, ?_⟩
      rw [hx_def]
      exact (extChartAt I α).right_inv hy_target
    have hdens_le : dens ≤ chartDensitySupPou (I := I) (M := M) g α := by
      rw [hdens_def, hx_def]
      exact chartDensitySupPou_le (I := I) (M := M) g α h_support_ne hy_image
    have hbound : dens ≤ chartDensitySupPou (I := I) (M := M) g α + 1 :=
      le_trans hdens_le (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul_of_nonneg_right hbound hρ_sq_nn

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma manifold_lintegral_pou_sq_normSq_eq_zero_of_empty
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T₀ : Π b : M, TensorRSSpace r s I b)
    (α : M)
    (h_support_empty :
      ¬ (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty) :
    (fun x : M => (chartAtlasPOU I M α : M → ℝ) x ^ 2 *
        ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2) = 0 := by
  classical
  rw [Set.not_nonempty_iff_eq_empty] at h_support_empty
  funext x
  have hρ_zero : (chartAtlasPOU I M α : M → ℝ) x = 0 := by
    have hx_notsupp : x ∉ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
      rw [h_support_empty]; exact Set.notMem_empty x
    exact image_eq_zero_of_notMem_tsupport hx_notsupp
  rw [hρ_zero]; simp

lemma ofReal_mul_le_of_mul_le_mul_right
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a * b ≤ c * b) :
    ENNReal.ofReal a * ENNReal.ofReal (b * d) ≤
      ENNReal.ofReal c * (ENNReal.ofReal b * ENNReal.ofReal d) := by
  calc
    ENNReal.ofReal a * ENNReal.ofReal (b * d)
        = (ENNReal.ofReal a * ENNReal.ofReal b) * ENNReal.ofReal d := by
          rw [ENNReal.ofReal_mul hb, mul_assoc]
    _ = ENNReal.ofReal (a * b) * ENNReal.ofReal d := by
      rw [ENNReal.ofReal_mul ha]
    _ ≤ ENNReal.ofReal (c * b) * ENNReal.ofReal d :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
    _ = ENNReal.ofReal c * (ENNReal.ofReal b * ENNReal.ofReal d) := by
      rw [ENNReal.ofReal_mul hc, mul_assoc]

private lemma lintegral_ofReal_le_mul_finset_sum
    {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (N : ℝ) (hN : 0 ≤ N)
    (f : X → ℝ) (F : ι → X → ℝ)
    (hF_nonneg : ∀ i ∈ S, ∀ x, 0 ≤ F i x)
    (hF_meas : ∀ i ∈ S, Measurable (F i))
    (hbound : ∀ x, f x ≤ N * ∑ i ∈ S, F i x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      ENNReal.ofReal N * ∑ i ∈ S, ∫⁻ x, ENNReal.ofReal (F i x) ∂μ := by
  classical
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (N * ∑ i ∈ S, F i x) ∂μ :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hbound x))
    _ = ∫⁻ x, ENNReal.ofReal N * (∑ i ∈ S, ENNReal.ofReal (F i x)) ∂μ :=
      lintegral_congr (fun x => by
        rw [ENNReal.ofReal_mul hN,
          ENNReal.ofReal_sum_of_nonneg (fun i hi => hF_nonneg i hi x)])
    _ = ENNReal.ofReal N * ∫⁻ x, ∑ i ∈ S, ENNReal.ofReal (F i x) ∂μ := by
      rw [lintegral_const_mul']
      exact ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal N * ∑ i ∈ S, ∫⁻ x, ENNReal.ofReal (F i x) ∂μ :=
      congrArg (ENNReal.ofReal N * ·)
        (lintegral_finsetSum S
          (fun i hi => ENNReal.measurable_ofReal.comp (hF_meas i hi)))

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem rawTensorConnLap_L2NormSq_le_chartSobolevRawNormPou
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g r s),
        Measurable
          (fun x : M =>
            ‖rawTensorConnLap (I := I) g r s
              (fun z : M => T.toSection z) x‖ ^ 2) →
          ∫⁻ x,
              (‖rawTensorConnLap (I := I) g r s
                  (fun z : M => T.toSection z) x‖ₑ : ℝ≥0∞) ^ 2
              ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
            ENNReal.ofReal
                (chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g) *
              chartSobolevRawNormPou (I := I) (M := M) g r s T := by
  classical
  refine ⟨chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g,
    chartSobolevRawNormPouBridgeConstant_nonneg (I := I) (M := M) g, ?_⟩
  intro T hraw_meas
  let T₀ : Π b : M, TensorRSSpace r s I b := fun z => T.toSection z
  let Sfin := chartAtlasPOUFinset (I := I) (M := M)
  let N : ℝ := Sfin.card
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let L : M → ℝ := fun x => ‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2
  let W : M → M → ℝ := fun α x => ((chartAtlasPOU I M α : M → ℝ) x) ^ 2
  let F : M → M → ℝ := fun α x => W α x * L x
  let inv : M → EuclN → M := fun α y =>
    (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let Q : M → EuclN → ℝ≥0∞ := fun α y =>
    ENNReal.ofReal (W α (inv α y)) *
      ENNReal.ofReal (tensorTrivProjPushedNormSq (I := I) (M := M) r s α
        (fun b => rawTensorConnLap (I := I) g r s T₀ b) y)
  let J : M → ℝ≥0∞ := fun α =>
    ∫⁻ y in chartTargetEuclid (I := I) (M := M) α, Q α y ∂(volume : Measure EuclN)
  let D : M → ℝ := fun α => chartDensitySupPou (I := I) (M := M) g α
  let cE : ℝ := euclideanHaarFactor E
  let C_inner : ℝ := cE * ∑ α ∈ Sfin, (D α + 1)
  have hcE_nn : 0 ≤ cE := (euclideanHaarFactor_pos (E := E)).le
  have hD_nn : ∀ α, 0 ≤ D α :=
    fun α => chartDensitySupPou_nonneg (I := I) (M := M) g α
  have h_int : ∫⁻ x, ENNReal.ofReal (L x) ∂μ ≤
      ENNReal.ofReal N * ∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (F α x) ∂μ :=
    lintegral_ofReal_le_mul_finset_sum μ Sfin N (Nat.cast_nonneg _) L F
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun α _ =>
        (((chartAtlasPOU I M α).contMDiff.continuous.measurable).pow_const 2).mul
          hraw_meas)
      (fun x => normSq_le_card_mul_sum_pou_sq_mul_normSq
        (I := I) (M := M) g T₀ x)
  have h_per_alpha : ∀ α ∈ Sfin,
      ∫⁻ x, ENNReal.ofReal (F α x) ∂μ ≤
        ENNReal.ofReal (cE * (D α + 1)) * J α := by
    intro α hα
    have h_support_ne : (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty :=
      (chartAtlasPOU_finset_mem.mp hα).mono (subset_tsupport _)
    have hpt : ∀ y, y ∈ chartTargetEuclid (I := I) (M := M) α →
        ENNReal.ofReal (chartDensity g α (inv α y)) *
            ENNReal.ofReal (F α (inv α y)) ≤ ENNReal.ofReal (D α + 1) * Q α y := by
      intro y hy
      dsimp only [Q]
      rw [← normSq_apply_eq_pushedNormSq (I := I) (M := M) g T₀ α hy]
      exact ofReal_mul_le_of_mul_le_mul_right (Real.sqrt_nonneg _) (sq_nonneg _)
        (add_nonneg (hD_nn α) zero_le_one)
        (chartDensity_mul_chartAtlasPOU_sq_le (I := I) (M := M) g α h_support_ne hy)
    have hchart :
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal (chartDensity g α (inv α y)) *
            ENNReal.ofReal (F α (inv α y)) ∂(volume : Measure EuclN) ≤
          ENNReal.ofReal (D α + 1) * J α := by
      calc
        _ ≤ ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal (D α + 1) * Q α y ∂(volume : Measure EuclN) :=
          setLIntegral_mono_ae' (chartTargetEuclid_measurableSet (I := I) (M := M) α)
            (Filter.Eventually.of_forall hpt)
        _ = ENNReal.ofReal (D α + 1) * J α := by
          rw [lintegral_const_mul']
          exact ENNReal.ofReal_ne_top
    calc
      _ = (euclideanHaarFactor E : ℝ≥0∞) *
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal (chartDensity g α (inv α y)) *
              ENNReal.ofReal (F α (inv α y)) ∂(volume : Measure EuclN) :=
        manifold_lintegral_pou_sq_normSq_eq_chartTarget
          (I := I) (M := M) g T₀ hraw_meas α
      _ ≤ (euclideanHaarFactor E : ℝ≥0∞) * (ENNReal.ofReal (D α + 1) * J α) :=
        mul_le_mul_right hchart _
      _ = ENNReal.ofReal (cE * (D α + 1)) * J α := by
        change (euclideanHaarFactor E : ℝ≥0∞) * (ENNReal.ofReal (D α + 1) * J α) =
          ENNReal.ofReal ((euclideanHaarFactor E : ℝ) * (D α + 1)) * J α
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal, mul_assoc]
  have hterm : ∀ α ∈ Sfin, cE * (D α + 1) ≤ C_inner := by
    intro α hα
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun β => D β + 1)
        (fun β _ => add_nonneg (hD_nn β) zero_le_one) hα) hcE_nn
  have hsum : (∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (F α x) ∂μ) ≤
      ENNReal.ofReal C_inner * ∑ α ∈ Sfin, J α := by
    calc
      _ ≤ ∑ α ∈ Sfin, ENNReal.ofReal C_inner * J α :=
        Finset.sum_le_sum (fun α hα =>
          (h_per_alpha α hα).trans
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hterm α hα)) _))
      _ = ENNReal.ofReal C_inner * ∑ α ∈ Sfin, J α := by rw [Finset.mul_sum]
  have hconstant : ENNReal.ofReal N * ENNReal.ofReal C_inner =
      ENNReal.ofReal (chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g) := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ N from Nat.cast_nonneg _)]
    rfl
  calc
    _ = ∫⁻ x, ENNReal.ofReal (L x) ∂μ := lintegral_congr (fun x => by
      change (‖rawTensorConnLap (I := I) g r s T₀ x‖ₑ : ℝ≥0∞) ^ 2 =
        ENNReal.ofReal (‖rawTensorConnLap (I := I) g r s T₀ x‖ ^ 2)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2])
    _ ≤ ENNReal.ofReal N * ∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (F α x) ∂μ := h_int
    _ ≤ ENNReal.ofReal N * (ENNReal.ofReal C_inner * ∑ α ∈ Sfin, J α) :=
      mul_le_mul_right hsum _
    _ = ENNReal.ofReal (chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g) *
        chartSobolevRawNormPou (I := I) (M := M) g r s T := by
      rw [← mul_assoc, hconstant]
      rfl

end Elliptic
end Analysis
end DifferentialGeometry

end
