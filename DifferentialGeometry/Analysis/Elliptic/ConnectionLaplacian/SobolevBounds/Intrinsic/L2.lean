import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.PointwiseBounds.PartitionOfUnitySobolevSummand
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.Measurability
import DifferentialGeometry.Analysis.Sobolev.Tensor.PartitionOfUnity.WeightedNorm
import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Localization

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter MeasureTheory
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
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private noncomputable def tensorPouSobolevNormSqSum_one
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (T : SmoothCcTensor g r s) : ℝ≥0∞ :=
  ∑' α : M,
    ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      ∑ j ∈ Finset.range 3,
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2)
          ∂(volume : Measure EuclN)

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorPouSobolevNorm_one_sq_eq
    [hcompact : CompactSpace M] [hboundary : I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (T : SmoothCcTensor g r s) :
    (tensorPouSobolevNorm (I := I) (M := M) g 1 T) ^ 2 =
      tensorPouSobolevNormSqSum_one (I := I) (M := M) g T := by
  let _ := hcompact
  let _ := hboundary
  classical
  rw [tensorPouSobolevNorm_eq]
  set BigSum : ℝ≥0∞ :=
    ∑' α : M,
      ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
        ∑ j ∈ Finset.range (2 * 1 + 1),
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2)
            ∂(volume : Measure EuclN) with hBigSum_def
  have hBigSum_eq : BigSum = tensorPouSobolevNormSqSum_one (I := I) (M := M) g T := by
    rw [hBigSum_def]; simp only [tensorPouSobolevNormSqSum_one]
  have h_pow : (BigSum ^ (1 / 2 : ℝ)) ^ 2 = BigSum := by
    rw [← ENNReal.rpow_natCast (BigSum ^ (1 / 2 : ℝ)) 2, ← ENNReal.rpow_mul]
    have h1 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by push_cast; ring
    rw [h1]; exact ENNReal.rpow_one BigSum
  rw [h_pow, hBigSum_eq]

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorPouSobolevNormSqSum_one_eq_finsetSum
    [hcompact : CompactSpace M] [hboundary : I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (T : SmoothCcTensor g r s) :
    tensorPouSobolevNormSqSum_one (I := I) (M := M) g T =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  ‖iteratedFDeriv ℝ j
                      (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)
              ∂(volume : Measure EuclN) := by
  let _ := hcompact
  let _ := hboundary
  classical
  unfold tensorPouSobolevNormSqSum_one
  rw [tsum_eq_sum (s := chartAtlasPOUFinset (I := I) (M := M))]
  intro α hα
  have hρ_zero : ∀ x : M,
      (chartAtlasPOU I M α : M → ℝ) x = 0 := fun x =>
    chartAtlasPOU_weight_zero_of_notMem (I := I) (M := M) hα x
  refine Finset.sum_eq_zero (fun IJ _ => ?_)
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h_integrand_zero : ∀ y : EuclN,
      ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2) = 0 := by
    intro y; rw [hρ_zero]; simp
  have heq : (fun y : EuclN =>
      ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2)) = (fun _ => 0) := by
    funext y; exact h_integrand_zero y
  rw [heq]; simp

variable (I M) in
private noncomputable def perChartDensityCeil
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) : ℝ :=
  open Classical in
  if h : (tsupport
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty then
    (exists_sup_chartDensity_on_pou_tsupport_image (I := I) (M := M) g α h).choose
  else 0

omit [NeZero (Module.finrank ℝ E)] in
private lemma perChartDensityCeil_nonneg
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M) :
    0 ≤ perChartDensityCeil (I := I) (M := M) g α := by
  classical
  unfold perChartDensityCeil
  by_cases h : (tsupport
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty
  · rw [dite_eq_left h]
    exact le_of_lt
      (exists_sup_chartDensity_on_pou_tsupport_image (I := I) (M := M) g α h).choose_spec.1
  · rw [dite_eq_right h]

omit [NeZero (Module.finrank ℝ E)] in
private lemma perChartDensityCeil_bound
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (h_support_ne :
      (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty)
    {y : E}
    (hy_image :
      y ∈ (extChartAt I α) '' (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))) :
    chartDensity g α ((extChartAt I α).symm y) ≤
      perChartDensityCeil (I := I) (M := M) g α := by
  classical
  unfold perChartDensityCeil
  rw [dite_eq_left h_support_ne]
  exact (exists_sup_chartDensity_on_pou_tsupport_image
    (I := I) (M := M) g α h_support_ne).choose_spec.2 y hy_image

private noncomputable def compNormSqOnM
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T₀ : SmoothCcTensor g r s)
    (α : M) (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) : M → ℝ :=
  fun b => ‖iteratedFDeriv ℝ j
    ((tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)
      ∘ (extChartAt I α).symm)
    (extChartAtExt (I := I) α b)‖ ^ 2

omit [NeZero (Module.finrank ℝ E)] in
private lemma compNormSqOnM_measurable
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T₀ : SmoothCcTensor g r s)
    (α : M) (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) :
    Measurable (compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j) :=
  measurable_tensorChartComponentRaw_iteratedFDeriv_normSq (I := I) (M := M) g r s T₀ α Idx Jdx j

omit [NeZero (Module.finrank ℝ E)] in
private lemma compNormSqOnM_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T₀ : SmoothCcTensor g r s)
    (α : M) (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) (b : M) :
    0 ≤ compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b :=
  sq_nonneg _

omit [NeZero (Module.finrank ℝ E)] in
private lemma compNormSqOnM_eq_of_mem_chartSource
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T₀ : SmoothCcTensor g r s)
    (α : M) (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) {b : M} (hb : b ∈ (chartAt H α).source) :
    compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b =
      ‖iteratedFDeriv ℝ j
          ((tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)
            ∘ (extChartAt I α).symm)
          ((extChartAt I α) b)‖ ^ 2 := by
  unfold compNormSqOnM
  rw [extChartAtExt_apply_of_mem (I := I) (α := α) hb]

omit [NeZero (Module.finrank ℝ E)] in
private lemma per_alpha_measurable_lintegral_le
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (CB : ℝ) (hCB_nn : 0 ≤ CB) (T₀ : SmoothCcTensor g r s) :
    ∫⁻ b, ENNReal.ofReal
        ((chartAtlasPOU I M α : M → ℝ) b * CB *
          ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              ∑ j ∈ Finset.range 3,
                compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal (CB * (euclideanHaarFactor E : ℝ) *
        (perChartDensityCeil (I := I) (M := M) g α + 1)) *
        ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  ‖iteratedFDeriv ℝ j
                      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α
                          IJ.1 IJ.2
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)
              ∂(volume : Measure EuclN) := by
  classical
  let n := Module.finrank ℝ E
  let Msup : ℝ := perChartDensityCeil (I := I) (M := M) g α + 1
  let c : ℝ≥0∞ := (euclideanHaarFactor E : ℝ≥0∞) * ENNReal.ofReal Msup
  let rho : M → ℝ := fun b => (chartAtlasPOU I M α : M → ℝ) b
  let x : EuclN → M := fun y => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let S : Set EuclN := chartTargetEuclid (I := I) (M := M) α
  let q : (Fin r → Fin n) → (Fin s → Fin n) → ℕ → M → ℝ :=
    fun Idx Jdx j =>
    compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j
  let f : (Fin r → Fin n) → (Fin s → Fin n) → ℕ → M → ℝ≥0∞ :=
    fun Idx Jdx j b => ENNReal.ofReal (rho b * q Idx Jdx j b)
  let G : M → ℝ≥0∞ := fun b =>
    ENNReal.ofReal (rho b * CB * ∑ Idx, ∑ Jdx, ∑ j ∈ Finset.range 3, q Idx Jdx j b)
  let F : (Fin r → Fin n) → (Fin s → Fin n) → ℕ → EuclN → ℝ≥0∞ :=
    fun Idx Jdx j y =>
    ENNReal.ofReal (rho (x y) *
      ‖iteratedFDeriv ℝ j
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx ∘
          (extChartAt I α).symm) ((toEuclidean (E := E)).symm y)‖ ^ 2)
  let J : (Fin r → Fin n) → (Fin s → Fin n) → ℕ → ℝ≥0∞ :=
    fun Idx Jdx j => ∫⁻ y in S, F Idx Jdx j y
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hrho_nn : ∀ b, 0 ≤ rho b := fun b => (chartAtlasPOU I M).nonneg α b
  have hrho_meas : Measurable rho :=
    (chartAtlasPOU I M α).contMDiff.continuous.measurable
  have hq_nn : ∀ Idx Jdx j b, 0 ≤ q Idx Jdx j b :=
    fun _ _ _ _ => compNormSqOnM_nonneg (I := I) (M := M) g r s T₀ α _ _ _ _
  have hq_meas : ∀ Idx Jdx j, Measurable (q Idx Jdx j) :=
    fun _ _ _ => compNormSqOnM_measurable (I := I) (M := M) g r s T₀ α _ _ _
  have hf_meas : ∀ Idx Jdx j, Measurable (f Idx Jdx j) :=
    fun Idx Jdx j => ENNReal.measurable_ofReal.comp (hrho_meas.mul (hq_meas Idx Jdx j))
  have hG_meas : Measurable G := by
    exact ENNReal.measurable_ofReal.comp ((hrho_meas.mul measurable_const).mul
      (Finset.measurable_sum _ (fun Idx _ =>
        Finset.measurable_sum _ (fun Jdx _ =>
          Finset.measurable_sum _ (fun j _ => hq_meas Idx Jdx j)))))
  have htotal : (∫⁻ b, G b ∂μ) ≤ c * ∫⁻ y in S, G (x y) := by
    have hsub : tsupport rho ⊆ (chartAt H α).source :=
      chartAtlasPOU_isSubordinate (I := I) (M := M) α
    have hzero_off : ∀ b, b ∉ (chartAt H α).source → G b = 0 := by
      intro b hb
      have hz : rho b = 0 := image_eq_zero_of_notMem_tsupport (fun h => hb (hsub h))
      change ENNReal.ofReal (rho b * CB * _) = 0
      rw [hz, zero_mul, zero_mul, ENNReal.ofReal_zero]
    have hpush : (∫⁻ b, G b ∂μ) = ∫⁻ b, G b ∂(chartLocalMeasure (I := I) g α) := by
      change (∫⁻ b, G b ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = _
      rw [riemannianVolumeMeasure_def]
      exact riemannianMeasure_lintegral_eq_chartLocalMeasure_of_supportIn
        (I := I) (M := M) g α hG_meas hzero_off
    have hbound : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
        ENNReal.ofReal (chartDensity g α (x y)) * G (x y) ≤
          ENNReal.ofReal Msup * G (x y) := by
      intro y hy
      by_cases hzero : rho (x y) = 0
      · have hz : G (x y) = 0 := by
          change ENNReal.ofReal (rho (x y) * CB * _) = 0
          rw [hzero, zero_mul, zero_mul, ENNReal.ofReal_zero]
        rw [hz, mul_zero, mul_zero]
      · have hmem : x y ∈ tsupport rho := subset_tsupport rho hzero
        have htarget : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
          rw [chartTargetEuclid_eq_preimage_symm] at hy
          exact hy
        have hx : (extChartAt I α) (x y) = (toEuclidean (E := E)).symm y :=
          (extChartAt I α).right_inv htarget
        have hd : chartDensity g α (x y) ≤ perChartDensityCeil (I := I) (M := M) g α :=
          perChartDensityCeil_bound (I := I) (M := M) g α ⟨x y, hmem⟩ ⟨x y, hmem, hx⟩
        have hd' : chartDensity g α (x y) ≤ Msup :=
          le_trans hd (le_add_of_nonneg_right zero_le_one)
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hd') zero_le
    calc
      (∫⁻ b, G b ∂μ) = (euclideanHaarFactor E : ℝ≥0∞) *
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal (chartDensity g α (x y)) * G (x y) :=
        hpush.trans (chartLocalMeasure_lintegral_eq_chartTargetEuclid
          (I := I) (M := M) g α (F := G) hG_meas)
      _ ≤ (euclideanHaarFactor E : ℝ≥0∞) *
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal Msup * G (x y) :=
        mul_le_mul_right (setLIntegral_mono_ae'
          (chartTargetEuclid_measurableSet (I := I) (M := M) α)
          (Filter.Eventually.of_forall hbound)) _
      _ = c * ∫⁻ y in chartTargetEuclid (I := I) (M := M) α, G (x y) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
  have h_distrib : ∀ b : M,
      G b = ENNReal.ofReal CB * ∑ Idx, ∑ Jdx, ∑ j ∈ Finset.range 3, f Idx Jdx j b := by
    intro b
    dsimp only [G]
    rw [mul_comm (rho b) CB, mul_assoc, ENNReal.ofReal_mul hCB_nn]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl (fun Idx _ => ?_)
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl (fun Jdx _ => ?_)
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro j _
        exact mul_nonneg (hrho_nn b) (hq_nn Idx Jdx j b)
      · intro Jdx _
        exact Finset.sum_nonneg (fun j _ => mul_nonneg (hrho_nn b) (hq_nn Idx Jdx j b))
    · intro Idx _
      exact Finset.sum_nonneg (fun Jdx _ =>
        Finset.sum_nonneg (fun j _ => mul_nonneg (hrho_nn b) (hq_nn Idx Jdx j b)))
  have hS : MeasurableSet S := chartTargetEuclid_measurableSet (I := I) (M := M) α
  have hmaps : MapsTo (toEuclidean (E := E)).symm S (extChartAt I α).target := by
    intro y hy
    change y ∈ chartTargetEuclid (I := I) (M := M) α at hy
    rw [chartTargetEuclid_eq_preimage_symm] at hy
    exact hy
  have hx_cont : ContinuousOn x S :=
    (continuousOn_extChartAt_symm (I := I) α).comp
      (toEuclidean (E := E)).symm.continuous.continuousOn hmaps
  have hx_meas : Measurable (fun y : S => x y) :=
    (continuousOn_iff_continuous_domRestrict.mp hx_cont).measurable
  have hf_ae : ∀ Idx Jdx j,
      AEMeasurable (fun y => f Idx Jdx j (x y)) ((volume : Measure EuclN).restrict S) := by
    intro Idx Jdx j
    exact aemeasurable_restrict_of_measurable_subtype hS ((hf_meas Idx Jdx j).comp hx_meas)
  have hsum_j_ae : ∀ Idx Jdx,
      AEMeasurable (fun y => ∑ j ∈ Finset.range 3, f Idx Jdx j (x y))
        ((volume : Measure EuclN).restrict S) := by
    intro Idx Jdx
    exact aemeasurable_restrict_of_measurable_subtype hS
      (Finset.measurable_sum _ (fun j _ => (hf_meas Idx Jdx j).comp hx_meas))
  have hsum_jk_ae : ∀ Idx,
      AEMeasurable (fun y => ∑ Jdx, ∑ j ∈ Finset.range 3, f Idx Jdx j (x y))
        ((volume : Measure EuclN).restrict S) := by
    intro Idx
    exact aemeasurable_restrict_of_measurable_subtype hS
      (Finset.measurable_sum _ (fun Jdx _ =>
        Finset.measurable_sum _ (fun j _ => (hf_meas Idx Jdx j).comp hx_meas)))
  have hon : ∀ Idx Jdx j y, y ∈ S → f Idx Jdx j (x y) = F Idx Jdx j y := by
    intro Idx Jdx j y hy
    have hb : x y ∈ (chartAt H α).source :=
      symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
    have hx : (extChartAt I α) (x y) = (toEuclidean (E := E)).symm y :=
      (extChartAt I α).right_inv (hmaps hy)
    change ENNReal.ofReal (rho (x y) * compNormSqOnM g r s T₀ α Idx Jdx j (x y)) = _
    rw [compNormSqOnM_eq_of_mem_chartSource g r s T₀ α Idx Jdx j hb, hx]
  have h_chart_rw : (∫⁻ y in S, G (x y)) =
      ENNReal.ofReal CB * ∑ Idx, ∑ Jdx, ∑ j ∈ Finset.range 3, J Idx Jdx j := by
    simp_rw [h_distrib]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [lintegral_finsetSum' _ (fun Idx _ => hsum_jk_ae Idx)]
    refine Finset.sum_congr rfl (fun Idx _ => ?_)
    rw [lintegral_finsetSum' _ (fun Jdx _ => hsum_j_ae Idx Jdx)]
    refine Finset.sum_congr rfl (fun Jdx _ => ?_)
    rw [lintegral_finsetSum' _ (fun j _ => hf_ae Idx Jdx j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact setLIntegral_congr_fun hS (hon Idx Jdx j)
  change (∫⁻ b, G b ∂μ) ≤ _
  refine le_trans htotal ?_
  rw [h_chart_rw, ← mul_assoc]
  have hconst : c * ENNReal.ofReal CB =
      ENNReal.ofReal (CB * (euclideanHaarFactor E : ℝ) * Msup) := by
    rw [mul_comm c]
    dsimp only [c]
    rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hCB_nn,
      ← ENNReal.ofReal_mul (mul_nonneg hCB_nn (NNReal.coe_nonneg _))]
  rw [hconst]
  exact le_of_eq (congrArg (fun z : ℝ≥0∞ =>
    ENNReal.ofReal (CB * (euclideanHaarFactor E : ℝ) * Msup) * z)
    (Fintype.sum_prod_type (fun IJ => ∑ j ∈ Finset.range 3, J IJ.1 IJ.2 j)).symm)

theorem rawTensorConnLap_intrinsicL2_le_tensorPouSobolevNorm_sq
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (T₀ : SmoothCcTensor g r s),
        ∫⁻ b, ENNReal.ofReal
            (riemannianFiberNormSq (I := I) (M := M) g r s b
              (rawTensorConnLap (I := I) g r s
                (fun z : M => T₀.toSection z) b))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
        C * (tensorPouSobolevNorm (I := I) (M := M) g 1 T₀) ^ 2 := by
  classical
  set n := Module.finrank ℝ E with hn_def
  set S : Finset M := chartAtlasPOUFinset (I := I) (M := M) with hS_def
  have h_bridge_choose :
      ∀ α : M, ∃ CB : ℝ, 0 ≤ CB ∧
        ∀ T₀' : SmoothCcTensor g r s,
          ∀ {b : M},
            b ∈ tsupport (fun x : M => ((chartAtlasPOU I M α
                : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
              chartLeviCivitaGoodSet (I := I) α →
            riemannianFiberNormSq (I := I) (M := M) g r s b
                (rawTensorConnLap (I := I) g r s
                  (fun z : M => T₀'.toSection z) b) ≤
              CB *
                (∑ Idx : Fin r → Fin n,
                  ∑ Jdx : Fin s → Fin n,
                    ∑ j ∈ Finset.range 3,
                      ‖iteratedFDeriv ℝ j
                          (tensorChartComponentRaw (I := I) (M := M) g r s T₀' α Idx Jdx
                            ∘ (extChartAt I α).symm)
                          ((extChartAt I α) b)‖ ^ 2) := by
    intro α
    exact rawTensorConnLap_riemannianFiberNormSq_le_chartPouSobolevSummand_T0_uniform
      (I := I) (M := M) g r s α
  choose CB hCB_nn hCB_le using h_bridge_choose
  set CB_max : ℝ := if hSne : S.Nonempty then S.sup' hSne CB else 1 with hCB_max_def
  have hCB_max_nn : 0 ≤ CB_max := by
    rw [hCB_max_def]
    by_cases hSne : S.Nonempty
    · rw [dite_eq_left hSne]
      obtain ⟨α₀, hα₀⟩ := hSne
      exact le_trans (hCB_nn α₀) (Finset.le_sup' CB hα₀)
    · rw [dite_eq_right hSne]; linarith
  have hCB_le_max : ∀ α ∈ S, CB α ≤ CB_max := by
    intro α hα
    rw [hCB_max_def]
    have hSne : S.Nonempty := ⟨α, hα⟩
    rw [dite_eq_left hSne]
    exact Finset.le_sup' CB hα
  set D_per_alpha : M → ℝ := fun α =>
    CB_max * (euclideanHaarFactor E : ℝ) *
      (perChartDensityCeil (I := I) (M := M) g α + 1) with hD_per_alpha_def
  have hD_nn : ∀ α, 0 ≤ D_per_alpha α := by
    intro α
    rw [hD_per_alpha_def]
    refine mul_nonneg (mul_nonneg hCB_max_nn (NNReal.coe_nonneg _)) ?_
    linarith [perChartDensityCeil_nonneg (I := I) (M := M) g α]
  set D_max : ℝ := if hSne : S.Nonempty then S.sup' hSne D_per_alpha else 1 with hD_max_def
  have hD_max_nn : 0 ≤ D_max := by
    rw [hD_max_def]
    by_cases hSne : S.Nonempty
    · rw [dite_eq_left hSne]
      obtain ⟨α₀, hα₀⟩ := hSne
      exact le_trans (hD_nn α₀) (Finset.le_sup' D_per_alpha hα₀)
    · rw [dite_eq_right hSne]; linarith
  have hD_α_le_max : ∀ α ∈ S, D_per_alpha α ≤ D_max := by
    intro α hα
    rw [hD_max_def]
    have hSne : S.Nonempty := ⟨α, hα⟩
    rw [dite_eq_left hSne]
    exact Finset.le_sup' D_per_alpha hα
  refine ⟨ENNReal.ofReal D_max, ENNReal.ofReal_ne_top, ?_⟩
  intro T₀
  set F : M → ℝ := fun b =>
    riemannianFiberNormSq (I := I) (M := M) g r s b
      (rawTensorConnLap (I := I) g r s
        (fun z : M => T₀.toSection z) b) with hF_def
  have hF_nn : ∀ b, 0 ≤ F b := fun b =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r s b _
  have hpou_sum : ∀ b : M,
      ∑ α ∈ S, (chartAtlasPOU I M α : M → ℝ) b = 1 := by
    intro b
    rw [hS_def]
    exact chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) b
  have hpou_nn : ∀ α b, 0 ≤ (chartAtlasPOU I M α : M → ℝ) b := fun α b =>
    (chartAtlasPOU I M).nonneg α b
  set H_alpha : M → M → ℝ≥0∞ := fun α b =>
    ENNReal.ofReal
      ((chartAtlasPOU I M α : M → ℝ) b * CB_max *
        ∑ Idx : Fin r → Fin n,
          ∑ Jdx : Fin s → Fin n,
            ∑ j ∈ Finset.range 3,
              compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b)
    with hH_alpha_def
  have hH_alpha_meas : ∀ α, Measurable (H_alpha α) := by
    intro α
    rw [hH_alpha_def]
    refine ENNReal.measurable_ofReal.comp ?_
    have hp_meas : Measurable (fun b : M => (chartAtlasPOU I M α : M → ℝ) b) :=
      (chartAtlasPOU I M α).contMDiff.continuous.measurable
    refine (hp_meas.mul measurable_const).mul ?_
    refine Finset.measurable_sum _ (fun _ _ => ?_)
    refine Finset.measurable_sum _ (fun _ _ => ?_)
    refine Finset.measurable_sum _ (fun _ _ => ?_)
    exact compNormSqOnM_measurable (I := I) (M := M) g r s T₀ α _ _ _
  have h_pointwise_M : ∀ b : M,
      ENNReal.ofReal (F b) ≤ ∑ α ∈ S, H_alpha α b := by
    intro b
    have h_per_α : ∀ α : M, α ∈ S →
        (chartAtlasPOU I M α : M → ℝ) b * F b ≤
          (chartAtlasPOU I M α : M → ℝ) b * CB_max *
            ∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
              compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b := by
      intro α hα_S
      by_cases hb_support : b ∈ tsupport
          (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
      · have hb_chartSource : b ∈ (chartAt H α).source :=
          (chartAtlasPOU_isSubordinate (I := I) (M := M) α) hb_support
        have hb_extSource : b ∈ (extChartAt I α).source := by
          rw [extChartAt_source_eq_chartAt_source]; exact hb_chartSource
        have hgood :
            chartLeviCivitaGoodSet (I := I) α = (extChartAt I α).source :=
          chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α
        have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := by
          rw [hgood]; exact hb_extSource
        have hb_inter : b ∈ tsupport
              (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
            chartLeviCivitaGoodSet (I := I) α := ⟨hb_support, hb_good⟩
        have hF_bd : F b ≤ CB α *
            (∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx
                    ∘ (extChartAt I α).symm)
                  ((extChartAt I α) b)‖ ^ 2) := hCB_le α T₀ hb_inter
        have h_sum_align :
            (∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx
                    ∘ (extChartAt I α).symm)
                  ((extChartAt I α) b)‖ ^ 2) =
            ∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
              compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b := by
          refine Finset.sum_congr rfl (fun _ _ => ?_)
          refine Finset.sum_congr rfl (fun _ _ => ?_)
          refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [compNormSqOnM_eq_of_mem_chartSource (I := I) (M := M)
              g r s T₀ α _ _ _ hb_chartSource]
        rw [h_sum_align] at hF_bd
        have h_sum_nn :
            0 ≤ ∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
              compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b := by
          refine Finset.sum_nonneg (fun _ _ => ?_)
          refine Finset.sum_nonneg (fun _ _ => ?_)
          refine Finset.sum_nonneg (fun _ _ => ?_)
          exact compNormSqOnM_nonneg (I := I) (M := M) g r s T₀ α _ _ _ _
        have hF_bd' : F b ≤ CB_max *
            (∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
              compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b) :=
          le_trans hF_bd (mul_le_mul_of_nonneg_right (hCB_le_max α hα_S) h_sum_nn)
        have h_mul := mul_le_mul_of_nonneg_left hF_bd' (hpou_nn α b)
        calc (chartAtlasPOU I M α : M → ℝ) b * F b
            ≤ (chartAtlasPOU I M α : M → ℝ) b * (CB_max *
                ∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
                  compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b) := h_mul
          _ = (chartAtlasPOU I M α : M → ℝ) b * CB_max *
                ∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
                  compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b := by ring
      · have hp0 : (chartAtlasPOU I M α : M → ℝ) b = 0 :=
          image_eq_zero_of_notMem_tsupport hb_support
        rw [hp0]
        ring_nf
        have h_sum_nn :
            0 ≤ ∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
              compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b := by
          refine Finset.sum_nonneg (fun _ _ => ?_)
          refine Finset.sum_nonneg (fun _ _ => ?_)
          refine Finset.sum_nonneg (fun _ _ => ?_)
          exact compNormSqOnM_nonneg (I := I) (M := M) g r s T₀ α _ _ _ _
        exact le_refl _
    have h_pou_F_eq : F b = ∑ α ∈ S, (chartAtlasPOU I M α : M → ℝ) b * F b := by
      conv_lhs => rw [show F b = 1 * F b from (one_mul _).symm,
                       ← hpou_sum b, Finset.sum_mul]
    have h_pt_real : F b ≤
        ∑ α ∈ S, (chartAtlasPOU I M α : M → ℝ) b * CB_max *
          ∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
            compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b := by
      rw [h_pou_F_eq]
      exact Finset.sum_le_sum (fun α hα => h_per_α α hα)
    have h_summand_nn : ∀ α ∈ S,
        0 ≤ (chartAtlasPOU I M α : M → ℝ) b * CB_max *
            ∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
              compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b := by
      intro α _
      refine mul_nonneg (mul_nonneg (hpou_nn α b) hCB_max_nn) ?_
      refine Finset.sum_nonneg (fun _ _ => ?_)
      refine Finset.sum_nonneg (fun _ _ => ?_)
      refine Finset.sum_nonneg (fun _ _ => ?_)
      exact compNormSqOnM_nonneg (I := I) (M := M) g r s T₀ α _ _ _ _
    have h_ofReal_le : ENNReal.ofReal (F b) ≤
        ENNReal.ofReal
          (∑ α ∈ S, (chartAtlasPOU I M α : M → ℝ) b * CB_max *
            ∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
              compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b) :=
      ENNReal.ofReal_le_ofReal h_pt_real
    have h_distrib : ENNReal.ofReal
        (∑ α ∈ S, (chartAtlasPOU I M α : M → ℝ) b * CB_max *
          ∑ Idx : Fin r → Fin n, ∑ Jdx : Fin s → Fin n, ∑ j ∈ Finset.range 3,
            compNormSqOnM (I := I) (M := M) g r s T₀ α Idx Jdx j b) =
        ∑ α ∈ S, H_alpha α b := by
      rw [ENNReal.ofReal_sum_of_nonneg h_summand_nn]
    rw [h_distrib] at h_ofReal_le
    exact h_ofReal_le
  have h_int_M_le :
      ∫⁻ b, ENNReal.ofReal (F b)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ∫⁻ b, ∑ α ∈ S, H_alpha α b
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    lintegral_mono h_pointwise_M
  have h_sum_swap :
      ∫⁻ b, ∑ α ∈ S, H_alpha α b
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∑ α ∈ S, ∫⁻ b, H_alpha α b
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    lintegral_finsetSum S (fun α _ => hH_alpha_meas α)
  rw [h_sum_swap] at h_int_M_le
  have h_per_α_int : ∀ α ∈ S,
      ∫⁻ b, H_alpha α b
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
        ENNReal.ofReal D_max *
          ∑ IJ : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (((chartAtlasPOU I M α : M → ℝ)
                      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α IJ.1 IJ.2
                          ∘ (extChartAt I α).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN) := by
    intro α hα
    have h_use := per_alpha_measurable_lintegral_le
      (I := I) (M := M) g r s α CB_max hCB_max_nn T₀
    refine le_trans h_use ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hD_α_le_max α hα)) _
  have h_sum_per_α :
      ∑ α ∈ S, ∫⁻ b, H_alpha α b
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ∑ α ∈ S,
        ENNReal.ofReal D_max *
          ∑ IJ : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (((chartAtlasPOU I M α : M → ℝ)
                      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α IJ.1 IJ.2
                          ∘ (extChartAt I α).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN) :=
    Finset.sum_le_sum h_per_α_int
  have h_pull :
      ∑ α ∈ S,
        ENNReal.ofReal D_max *
          ∑ IJ : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (((chartAtlasPOU I M α : M → ℝ)
                      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α IJ.1 IJ.2
                          ∘ (extChartAt I α).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN) =
      ENNReal.ofReal D_max *
        ∑ α ∈ S,
          ∑ IJ : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (((chartAtlasPOU I M α : M → ℝ)
                      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α IJ.1 IJ.2
                          ∘ (extChartAt I α).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN) := by
    rw [Finset.mul_sum]
  rw [h_pull] at h_sum_per_α
  have h_inner_eq :
      ∑ α ∈ S,
        ∑ IJ : (Fin r → Fin n) × (Fin s → Fin n),
          ∑ j ∈ Finset.range 3,
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  ‖iteratedFDeriv ℝ j
                      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α IJ.1 IJ.2
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)
              ∂(volume : Measure EuclN) =
        (tensorPouSobolevNorm (I := I) (M := M) g 1 T₀) ^ 2 := by
    rw [tensorPouSobolevNorm_one_sq_eq (I := I) (M := M) g T₀]
    rw [tensorPouSobolevNormSqSum_one_eq_finsetSum (I := I) (M := M) g T₀, ← hS_def]
  change ∫⁻ b, ENNReal.ofReal
        (riemannianFiberNormSq (I := I) (M := M) g r s b
          (rawTensorConnLap (I := I) g r s
            (fun z : M => T₀.toSection z) b))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ENNReal.ofReal D_max * (tensorPouSobolevNorm (I := I) (M := M) g 1 T₀) ^ 2
  have hLHS_eq : (fun b : M => ENNReal.ofReal
        (riemannianFiberNormSq (I := I) (M := M) g r s b
          (rawTensorConnLap (I := I) g r s
            (fun z : M => T₀.toSection z) b))) =
      fun b : M => ENNReal.ofReal (F b) := by
    funext b; rw [hF_def]
  rw [hLHS_eq]
  calc ∫⁻ b, ENNReal.ofReal (F b)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g)
      ≤ ∑ α ∈ S, ∫⁻ b, H_alpha α b
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := h_int_M_le
    _ ≤ ENNReal.ofReal D_max *
        ∑ α ∈ S,
          ∑ IJ : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (((chartAtlasPOU I M α : M → ℝ)
                      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α IJ.1 IJ.2
                          ∘ (extChartAt I α).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN) := h_sum_per_α
    _ = ENNReal.ofReal D_max * (tensorPouSobolevNorm (I := I) (M := M) g 1 T₀) ^ 2 := by
        rw [h_inner_eq]

end Elliptic
end Analysis
end DifferentialGeometry

end
