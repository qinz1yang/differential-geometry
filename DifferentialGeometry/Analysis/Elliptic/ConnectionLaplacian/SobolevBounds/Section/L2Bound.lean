import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.FrameTrace
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.Tensor
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Operator.Representation
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.PartitionOfUnityL2
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.SecondDerivativeRepresentation
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.IntrinsicComponent
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.ChartPullbackFirstDerivative
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.ChartPullbackValue
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.IntrinsicFirstDerivative
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.SlotCorrection.ChartComponentFormula
import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.Transition
import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.ChartSobolevDensity
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.Representation.TensorReprFromFrame
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2Bound
import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.ChartTwistIdentity
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.ChartTwistBound
import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.Tensor.SlotChartSmoothness
import DifferentialGeometry.External.DeGiorgi.BallExtension.RoughInput

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open MeasureTheory
open scoped Manifold Topology Bundle ContDiff BigOperators ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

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

noncomputable def chartSobolevSectionNormPou
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    ℝ≥0∞ :=
  ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
    ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
      ENNReal.ofReal
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) *
        ENNReal.ofReal
          (tensorTrivProjPushedNormSq (I := I) (M := M) r s α
            (fun b : M => T.toSection b) y)
      ∂(volume : Measure EuclN)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
@[simp] lemma chartSobolevSectionNormPou_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    chartSobolevSectionNormPou (I := I) (M := M) g r s T =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) *
            ENNReal.ofReal
              (tensorTrivProjPushedNormSq (I := I) (M := M) r s α
                (fun b : M => T.toSection b) y)
          ∂(volume : Measure EuclN) := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma normSq_section_le_card_mul_sum_pou_sq_mul_normSq
    {r s : ℕ} (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    (‖T x‖ ^ 2 : ℝ) ≤
      ((chartAtlasPOUFinset (I := I) (M := M)).card : ℝ) *
        ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
            ‖T x‖ ^ 2 := by
  classical
  set v : ℝ := ‖T x‖ with hv_def
  set sset : Finset M := chartAtlasPOUFinset (I := I) (M := M) with hs_def
  have h_sum :=
    chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x
  have hv_sq_eq :
      v ^ 2 = (∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 := by
    have heq : ∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v = v := by
      rw [← Finset.sum_mul, h_sum, one_mul]
    rw [heq]
  have hCS : (∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 ≤
      (sset.card : ℝ) *
        ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 := by
    have hbase := Finset.sum_mul_sq_le_sq_mul_sq sset
      (fun _ : M => (1 : ℝ))
      (fun α : M => (chartAtlasPOU I M α : M → ℝ) x * v)
    simp only [one_mul, one_pow] at hbase
    have h_sum_one : (∑ _α ∈ sset, (1 : ℝ)) = (sset.card : ℝ) := by simp
    rw [h_sum_one] at hbase
    exact hbase
  have h_factor_eq : ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 =
      ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 * v ^ 2 :=
    Finset.sum_congr rfl (fun α _ => by ring)
  rw [h_factor_eq] at hCS
  calc (‖T x‖ ^ 2 : ℝ)
      = v ^ 2 := rfl
    _ = (∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 := hv_sq_eq
    _ ≤ (sset.card : ℝ) *
          ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 * v ^ 2 := hCS

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma manifold_lintegral_pou_sq_section_normSq_eq_chartTarget
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g r s)
    (hsec_meas :
      Measurable (fun x : M => ‖T.toSection x‖ ^ 2))
    (α : M) :
    ∫⁻ x,
        ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
            ‖T.toSection x‖ ^ 2)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      (euclideanHaarFactor E : ℝ≥0∞) *
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2 *
                ‖T.toSection
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ ^ 2)
          ∂(volume : Measure EuclN) := by
  classical
  set F : M → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
      ‖T.toSection x‖ ^ 2) with hF_def
  have hF_meas : Measurable F := by
    rw [hF_def]
    exact ENNReal.measurable_ofReal.comp
      ((((chartAtlasPOU I M α)).contMDiff.continuous.measurable.pow_const 2).mul hsec_meas)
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
      ‖T.toSection x‖ ^ 2) = 0
    rw [hρ_zero]
    simp
  rw [show riemannianVolumeMeasure (I := I) (M := M) g =
      riemannianMeasure (I := I) g (chartAtlasPOU I M) from rfl]
  rw [riemannianMeasure_lintegral_eq_chartLocalMeasure_of_supportIn
      (I := I) (M := M) g α hF_meas hF_support]
  rw [chartLocalMeasure_lintegral_eq_chartTargetEuclid
      (I := I) (M := M) g α hF_meas]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma section_normSq_apply_eq_pushedNormSq
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g r s)
    (α : M) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (‖T.toSection ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ ^ 2
        : ℝ) =
      tensorTrivProjPushedNormSq (I := I) (M := M) r s α
        (fun b : M => T.toSection b) y := by
  classical
  rw [tensorTrivProjPushedNormSq_apply_of_mem
      (I := I) (M := M) r s α
      (fun b : M => T.toSection b) hy]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma density_pou_sq_le_section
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
  by_cases hρ_zero : ρ = 0
  · rw [show ρ ^ 2 = 0 from by rw [hρ_zero]; ring]
    simp
  · have hy_image : (toEuclidean (E := E)).symm y ∈
        (extChartAt I α) '' (tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :=
      ⟨x, subset_tsupport _ (Function.mem_support.mpr hρ_zero), by
        rw [hx_def]
        exact (extChartAt I α).right_inv (by
          rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
          exact hy)⟩
    have hdens_le : dens ≤ chartDensitySupPou (I := I) (M := M) g α := by
      rw [hdens_def, hx_def]
      exact chartDensitySupPou_le (I := I) (M := M) g α h_support_ne hy_image
    exact mul_le_mul_of_nonneg_right
      (le_trans hdens_le (le_add_of_nonneg_right zero_le_one)) (sq_nonneg ρ)

private lemma section_ofReal_weighted_mul_le
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a * b ≤ c * b) :
    ENNReal.ofReal a * ENNReal.ofReal (b * d) ≤
      ENNReal.ofReal c * (ENNReal.ofReal b * ENNReal.ofReal d) := by
  rw [ENNReal.ofReal_mul hb, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem tensorSection_L2NormSq_le_chartSobolevSectionNormPou
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g r s),
        Measurable (fun x : M => ‖T.toSection x‖ ^ 2) →
          ∫⁻ x, (‖T.toSection x‖ₑ : ℝ≥0∞) ^ 2
              ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
            ENNReal.ofReal
                (chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g) *
              chartSobolevSectionNormPou (I := I) (M := M) g r s T := by
  classical
  refine ⟨chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g,
    chartSobolevRawNormPouBridgeConstant_nonneg (I := I) (M := M) g, ?_⟩
  intro T hsec_meas
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let Sfin : Finset M := chartAtlasPOUFinset (I := I) (M := M)
  let cE : ℝ := (euclideanHaarFactor E : ℝ)
  let D : M → ℝ := fun α => chartDensitySupPou (I := I) (M := M) g α + 1
  let f : M → ℝ := fun x => ‖T.toSection x‖ ^ 2
  let ρ : M → M → ℝ := fun α x => (chartAtlasPOU I M α : M → ℝ) x
  let X : M → EuclN → M := fun α y =>
    (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let W : M → M → ℝ := fun α x => (ρ α x) ^ 2 * f x
  let Q : M → EuclN → ℝ≥0∞ := fun α y =>
    ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) *
      ENNReal.ofReal
        (tensorTrivProjPushedNormSq (I := I) (M := M) r s α
          (fun b : M => T.toSection b) y)
  let J : M → ℝ≥0∞ := fun α =>
    ∫⁻ y in chartTargetEuclid (I := I) (M := M) α, Q α y
      ∂(volume : Measure EuclN)
  let K : ℝ := cE * ∑ α ∈ Sfin, D α
  have hcE_nn : 0 ≤ cE := (euclideanHaarFactor_pos (E := E)).le
  have hD_nn : ∀ α, 0 ≤ D α := fun α =>
    add_nonneg (chartDensitySupPou_nonneg (I := I) (M := M) g α) zero_le_one
  have hW_nn : ∀ α x, 0 ≤ W α x := fun α x =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hW_meas : ∀ α, Measurable (fun x => ENNReal.ofReal (W α x)) := by
    intro α
    have hρ_meas : Measurable (fun x : M => (chartAtlasPOU I M α : M → ℝ) x) :=
      (chartAtlasPOU I M α).contMDiff.continuous.measurable
    exact ENNReal.measurable_ofReal.comp ((hρ_meas.pow_const 2).mul hsec_meas)
  have henorm_sq :
      (fun x : M => (‖T.toSection x‖ₑ : ℝ≥0∞) ^ 2) =
        (fun x : M => ENNReal.ofReal (‖T.toSection x‖ ^ 2)) := by
    funext x
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  rw [henorm_sq]
  have hpointwise : ∀ x : M,
      ENNReal.ofReal (f x) ≤
        ENNReal.ofReal (Sfin.card : ℝ) *
          ∑ α ∈ Sfin, ENNReal.ofReal (W α x) := by
    intro x
    exact (ENNReal.ofReal_le_ofReal
      (normSq_section_le_card_mul_sum_pou_sq_mul_normSq
        (I := I) (M := M) (r := r) (s := s) (fun b => T.toSection b) x)).trans_eq
      ((ENNReal.ofReal_mul (Nat.cast_nonneg _)).trans
        (congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (Sfin.card : ℝ) * z)
          (ENNReal.ofReal_sum_of_nonneg (fun α _ => hW_nn α x))))
  have hman :
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
        ENNReal.ofReal (Sfin.card : ℝ) *
          ∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (W α x) ∂μ := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (Sfin.card : ℝ) *
          ∑ α ∈ Sfin, ENNReal.ofReal (W α x) ∂μ := lintegral_mono hpointwise
      _ = ENNReal.ofReal (Sfin.card : ℝ) *
          ∫⁻ x, ∑ α ∈ Sfin, ENNReal.ofReal (W α x) ∂μ := by
        apply MeasureTheory.lintegral_const_mul'
        exact ENNReal.ofReal_ne_top
      _ = _ := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (Sfin.card : ℝ) * z)
        (lintegral_finsetSum _ (fun α _ => hW_meas α))
  have hchart : ∀ α ∈ Sfin,
      ∫⁻ x, ENNReal.ofReal (W α x) ∂μ ≤ ENNReal.ofReal (cE * D α) * J α := by
    intro α hα
    have h_support_ne : (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty := by
      change α ∈ chartAtlasPOUFinset (I := I) (M := M) at hα
      rw [chartAtlasPOU_finset_mem] at hα
      exact hα.mono (subset_tsupport _)
    let F : EuclN → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (chartDensity g α (X α y)) * ENNReal.ofReal (W α (X α y))
    have hpt : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
        F y ≤ ENNReal.ofReal (D α) * Q α y := by
      intro y hy
      have hnorm :
          tensorTrivProjPushedNormSq (I := I) (M := M) r s α
            (fun b : M => T.toSection b) y = f (X α y) :=
        (section_normSq_apply_eq_pushedNormSq
          (I := I) (M := M) (r := r) (s := s) g T α hy).symm
      have hQ : Q α y = ENNReal.ofReal ((ρ α (X α y)) ^ 2) *
          ENNReal.ofReal (f (X α y)) :=
        congrArg (fun z : ℝ => ENNReal.ofReal ((ρ α (X α y)) ^ 2) *
          ENNReal.ofReal z) hnorm
      change ENNReal.ofReal (chartDensity g α (X α y)) *
          ENNReal.ofReal ((ρ α (X α y)) ^ 2 * f (X α y)) ≤ _
      exact (section_ofReal_weighted_mul_le
        (Real.sqrt_nonneg _) (sq_nonneg _) (hD_nn α)
        (density_pou_sq_le_section (I := I) (M := M) g α h_support_ne hy)).trans_eq
          (congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (D α) * z) hQ.symm)
    have hint :
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α, F y
            ∂(volume : Measure EuclN) ≤
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal (D α) * Q α y ∂(volume : Measure EuclN) :=
      MeasureTheory.setLIntegral_mono_ae'
        (chartTargetEuclid_measurableSet (I := I) (M := M) α)
        (Filter.Eventually.of_forall hpt)
    calc
      _ = (euclideanHaarFactor E : ℝ≥0∞) *
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α, F y
            ∂(volume : Measure EuclN) :=
        manifold_lintegral_pou_sq_section_normSq_eq_chartTarget
          (I := I) (M := M) g T hsec_meas α
      _ ≤ (euclideanHaarFactor E : ℝ≥0∞) *
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal (D α) * Q α y ∂(volume : Measure EuclN) :=
        mul_le_mul_right hint _
      _ = ((euclideanHaarFactor E : ℝ≥0∞) * ENNReal.ofReal (D α)) * J α := by
        have hpull :
            (∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal (D α) * Q α y ∂(volume : Measure EuclN)) =
                ENNReal.ofReal (D α) * J α := by
          apply MeasureTheory.lintegral_const_mul'
          exact ENNReal.ofReal_ne_top
        exact (congrArg (fun z : ℝ≥0∞ => (euclideanHaarFactor E : ℝ≥0∞) * z)
          hpull).trans (mul_assoc _ _ _).symm
      _ = _ := by
        have hcoe : ENNReal.ofReal cE = (euclideanHaarFactor E : ℝ≥0∞) :=
          ENNReal.ofReal_coe_nnreal
        have hc : (euclideanHaarFactor E : ℝ≥0∞) * ENNReal.ofReal (D α) =
            ENNReal.ofReal (cE * D α) :=
          (congrArg (fun z : ℝ≥0∞ => z * ENNReal.ofReal (D α))
            hcoe.symm).trans
              (ENNReal.ofReal_mul hcE_nn).symm
        exact congrArg (fun z : ℝ≥0∞ => z * J α) hc
  have hterm : ∀ α ∈ Sfin, cE * D α ≤ K := by
    intro α hα
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun β _ => hD_nn β) hα) hcE_nn
  have hsum :
      ∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (W α x) ∂μ ≤
        ENNReal.ofReal K * ∑ α ∈ Sfin, J α := by
    calc
      _ ≤ ∑ α ∈ Sfin, ENNReal.ofReal K * J α := by
        refine Finset.sum_le_sum ?_
        intro α hα
        exact (hchart α hα).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hterm α hα)) _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hconstant : ENNReal.ofReal (Sfin.card : ℝ) * ENNReal.ofReal K =
      ENNReal.ofReal (chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g) := by
    exact (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
  have hJ : (∑ α ∈ Sfin, J α) =
      chartSobolevSectionNormPou (I := I) (M := M) g r s T := rfl
  calc
    _ ≤ ENNReal.ofReal (Sfin.card : ℝ) *
        ∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (W α x) ∂μ := hman
    _ ≤ ENNReal.ofReal (Sfin.card : ℝ) *
        (ENNReal.ofReal K * ∑ α ∈ Sfin, J α) := mul_le_mul_right hsum _
    _ = _ := (mul_assoc _ _ _).symm.trans
      (congrArg₂ (fun a b : ℝ≥0∞ => a * b) hconstant hJ)

end Elliptic
end Analysis
end DifferentialGeometry

end
