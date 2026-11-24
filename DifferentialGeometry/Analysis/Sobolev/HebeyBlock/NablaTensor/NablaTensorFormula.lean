module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.Inclusion
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChartParallelTransportOpNorm.UniformChartBounds

@[expose] public section

section

noncomputable section

open scoped BigOperators

namespace ContinuousMultilinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

theorem sum_basis_apply_sq_le_card_pow_mul_opNorm_sq
    (b : OrthonormalBasis ι ℝ E) (j : ℕ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) ℝ) :
    (∑ i : Fin j → ι, ‖A (fun k => b (i k))‖ ^ 2) ≤
      ((Fintype.card ι : ℝ) ^ j) * ‖A‖ ^ 2 := by
  classical
  have hterm : ∀ i : Fin j → ι,
      ‖A (fun k => b (i k))‖ ≤ ‖A‖ := by
    intro i
    refine (A.le_opNorm (fun k => b (i k))).trans ?_
    have hprod : (∏ k : Fin j, ‖b (i k)‖) = 1 := by
      refine Finset.prod_eq_one ?_
      intro k _
      exact b.orthonormal.norm_eq_one (i k)
    rw [hprod, mul_one]
  have hsum :
      (∑ i : Fin j → ι, ‖A (fun k => b (i k))‖ ^ 2) ≤
        ∑ _ : Fin j → ι, ‖A‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hterm i) 2
  have hcard : (Finset.univ : Finset (Fin j → ι)).card =
      (Fintype.card ι) ^ j := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  calc
    (∑ i : Fin j → ι, ‖A (fun k => b (i k))‖ ^ 2)
        ≤ ∑ _ : Fin j → ι, ‖A‖ ^ 2 := hsum
    _ = ((Finset.univ : Finset (Fin j → ι)).card : ℝ) * ‖A‖ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Fintype.card ι : ℝ) ^ j) * ‖A‖ ^ 2 := by
      rw [hcard]
      push_cast
      ring

end ContinuousMultilinearMap

end
end

open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Sobolev.HebeyBlock

open Bundle
open MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff BigOperators ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem nabla_equals_partial_plus_christoffel_on_tensors
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (T : Π b : M, TensorRSSpace r s I b)
    (X : Π b : M, TangentSpace I b) (b : M) :
    chartTensorRSCovariantDerivative (I := I) r s g α T X b =
      tensorRSIntrinsicChartCLM (I := I) r s α T b (X b)
        + (∑ k : Fin r,
            chartTensorRSInputSlotCorrection (I := I) r s g α T X b k)
        - (∑ l : Fin s,
            chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l) :=
  chartTensorRSCovariantDerivative_def (I := I) r s g α T X b

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma basis_sum_sq_le_opNorm_sq_E
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
      |(iteratedFDeriv ℝ j
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
              ∘ (extChartAt I α).symm
              ∘ (toEuclidean (E := E)).symm) y)
          (fun i => EuclideanSpace.basisFun
            (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2 ≤
      ((Module.finrank ℝ E : ℝ) ^ j) *
        (‖((toEuclidean (E := E)).symm :
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ ^ (2 * j)) *
        ‖iteratedFDeriv ℝ j
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
              ∘ (extChartAt I α).symm)
            ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
  classical
  set Lsymm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E :=
    ((toEuclidean (E := E)).symm
      : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E) with hLsymm_def
  set A : ContinuousMultilinearMap ℝ
      (fun _ : Fin j => E) ℝ :=
    iteratedFDeriv ℝ j
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
          ∘ (extChartAt I α).symm)
        ((toEuclidean (E := E)).symm y) with hA_def
  set B : ContinuousMultilinearMap ℝ
      (fun _ : Fin j => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ :=
    iteratedFDeriv ℝ j
        (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
          ∘ (extChartAt I α).symm
          ∘ (toEuclidean (E := E)).symm) y with hB_def
  have hBeq : B =
      A.compContinuousLinearMap (fun _ : Fin j => Lsymm) := by
    rw [hB_def, hA_def, hLsymm_def]
    exact iteratedFDeriv_tensorChartComponentRaw_comp_toEuclidean_symm
      (I := I) (M := M) g r s T α Idx Jdx j hy
  have hB_norm_le : ‖B‖ ≤ ‖A‖ * (‖Lsymm‖ ^ j) := by
    calc ‖B‖
        = ‖A.compContinuousLinearMap (fun _ : Fin j => Lsymm)‖ := by rw [hBeq]
      _ ≤ ‖A‖ * ∏ _ : Fin j, ‖Lsymm‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖A‖ * (‖Lsymm‖ ^ j) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hB_sq_le : ‖B‖ ^ 2 ≤ (‖A‖ ^ 2) * (‖Lsymm‖ ^ (2 * j)) := by
    have h1 : ‖B‖ ^ 2 ≤ (‖A‖ * (‖Lsymm‖ ^ j)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg B) hB_norm_le 2
    have h2 : (‖A‖ * (‖Lsymm‖ ^ j)) ^ 2 =
        (‖A‖ ^ 2) * (‖Lsymm‖ ^ (2 * j)) := by
      rw [mul_pow]
      congr 1
      rw [← pow_mul, mul_comm j 2]
    rwa [h2] at h1
  have hsum := ContinuousMultilinearMap.sum_basis_apply_sq_le_card_pow_mul_opNorm_sq
    (b := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ) j B
  have hsum' : (∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
      ‖B (fun i => EuclideanSpace.basisFun
        (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))‖ ^ 2) ≤
      ((Module.finrank ℝ E : ℝ) ^ j) * ‖B‖ ^ 2 := by
    simpa using hsum
  change (∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
      |B (fun i => EuclideanSpace.basisFun
        (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2) ≤
    ((Module.finrank ℝ E : ℝ) ^ j) *
      (‖Lsymm‖ ^ (2 * j)) * ‖A‖ ^ 2
  have h_abs : (∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
      |B (fun i => EuclideanSpace.basisFun
        (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2) =
      ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
        ‖B (fun i => EuclideanSpace.basisFun
          (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.norm_eq_abs]
  calc
    (∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
        |B (fun i => EuclideanSpace.basisFun
          (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
        = ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
            ‖B (fun i => EuclideanSpace.basisFun
              (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))‖ ^ 2 := h_abs
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ j) * ‖B‖ ^ 2 := hsum'
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ j) *
          ((‖A‖ ^ 2) * (‖Lsymm‖ ^ (2 * j))) :=
        mul_le_mul_of_nonneg_left hB_sq_le (by positivity)
    _ = ((Module.finrank ℝ E : ℝ) ^ j) *
          (‖Lsymm‖ ^ (2 * j)) * ‖A‖ ^ 2 := by ring

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private lemma per_alpha_j_basis_integral_bound
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (j : ℕ) (CE : ℝ)
    (hCE : ((Module.finrank ℝ E : ℝ) ^ j) *
        (‖((toEuclidean (E := E)).symm :
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ ^ (2 * j))
            ≤ CE)
    (hCE_nn : 0 ≤ CE) :
    ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
      ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
        ENNReal.ofReal
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            |(iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α
                      Idx Jdx
                    ∘ (extChartAt I α).symm
                    ∘ (toEuclidean (E := E)).symm)
                  y)
                (fun i => EuclideanSpace.basisFun
                  (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
        ∂(volume :
          Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ≤
      ENNReal.ofReal CE *
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2)
          ∂(volume :
            Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
  classical
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
    (toEuclidean (E := E)).symm
  let f : E → ℝ :=
    tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx
      ∘ (extChartAt I α).symm
  let ρ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y => (chartAtlasPOU I M α : M → ℝ) ((extChartAt I α).symm (L y))
  let Bsq : (Fin j → Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun basisIdx y => |(iteratedFDeriv ℝ j (f ∘ L) y)
      (fun i => EuclideanSpace.basisFun
        (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2
  let Asq : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y => ‖iteratedFDeriv ℝ j f (L y)‖ ^ 2
  let μ : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    volume.restrict (chartTargetEuclid (I := I) (M := M) α)
  change (∑ basisIdx, ∫⁻ y, ENNReal.ofReal (ρ y * Bsq basisIdx y) ∂μ) ≤
    ENNReal.ofReal CE * ∫⁻ y, ENNReal.ofReal (ρ y * Asq y) ∂μ
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun y => (chartAtlasPOU I M).nonneg α _
  have hBsq_nn : ∀ basisIdx y, 0 ≤ Bsq basisIdx y := fun _ _ => sq_nonneg _
  have hAsq_nn : ∀ y, 0 ≤ Asq y := fun _ => sq_nonneg _
  have h_pt : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      ∑ basisIdx, ENNReal.ofReal (ρ y * Bsq basisIdx y) ≤
        ENNReal.ofReal CE * ENNReal.ofReal (ρ y * Asq y) := by
    intro y hy
    have h_basis_bound : ∑ basisIdx, Bsq basisIdx y ≤
        ((Module.finrank ℝ E : ℝ) ^ j) *
          (‖(L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ ^
            (2 * j)) * Asq y :=
      basis_sum_sq_le_opNorm_sq_E (I := I) (M := M) g r s T α Idx Jdx j hy
    have h_inner_le : ∑ basisIdx, Bsq basisIdx y ≤ CE * Asq y :=
      h_basis_bound.trans (mul_le_mul_of_nonneg_right hCE (hAsq_nn y))
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun basisIdx _ => mul_nonneg (hρ_nn y) (hBsq_nn basisIdx y)),
      ← Finset.mul_sum]
    calc ENNReal.ofReal (ρ y * ∑ basisIdx, Bsq basisIdx y)
        ≤ ENNReal.ofReal (ρ y * (CE * Asq y)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h_inner_le (hρ_nn y))
      _ = ENNReal.ofReal CE * ENNReal.ofReal (ρ y * Asq y) := by
          rw [mul_left_comm (ρ y) CE (Asq y), ENNReal.ofReal_mul hCE_nn]
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_meas_set : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    h_open.measurableSet
  have h_pou : ContinuousOn ρ (chartTargetEuclid (I := I) (M := M) α) :=
    continuousOn_chartAtlasPOU_comp_extChartAt_symm_comp_toEuclidean_symm (I := I) (M := M) α
  have h_cdOn : ContDiffOn ℝ ∞ (f ∘ L)
      (chartTargetEuclid (I := I) (M := M) α) :=
    contDiffOn_tensorChartComponentRaw_comp_extChartAt_symm_toEuclidean_symm (I := I) (M := M) g r s T α Idx Jdx
  have h_iter_contOn : ContinuousOn (iteratedFDeriv ℝ j (f ∘ L))
      (chartTargetEuclid (I := I) (M := M) α) := by
    intro y hy
    have h_cd : ContDiffAt ℝ ∞ (f ∘ L) y :=
      h_cdOn.contDiffAt (h_open.mem_nhds hy)
    exact (h_cd.continuousAt_iteratedFDeriv (k := j)
      (by exact_mod_cast le_top)).continuousWithinAt
  have h_basis_aem : ∀ basisIdx,
      AEMeasurable (fun y => ENNReal.ofReal (ρ y * Bsq basisIdx y)) μ := by
    intro basisIdx
    have h_apply : Continuous
        (fun A : ContinuousMultilinearMap ℝ
            (fun _ : Fin j => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ℝ =>
          A (fun i => EuclideanSpace.basisFun
            (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))) :=
      continuous_eval_const _
    have h_full_cont : ContinuousOn (fun y => ρ y * Bsq basisIdx y)
        (chartTargetEuclid (I := I) (M := M) α) :=
      h_pou.mul ((h_apply.comp_continuousOn h_iter_contOn).abs.pow 2)
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (h_full_cont.aestronglyMeasurable h_meas_set).aemeasurable
  have h_swap_sum : (∑ basisIdx, ∫⁻ y, ENNReal.ofReal (ρ y * Bsq basisIdx y) ∂μ) =
      ∫⁻ y, ∑ basisIdx, ENNReal.ofReal (ρ y * Bsq basisIdx y) ∂μ := by
    rw [MeasureTheory.lintegral_finsetSum' _ (fun basisIdx _ => h_basis_aem basisIdx)]
  have h_pt_le : (∫⁻ y, ∑ basisIdx, ENNReal.ofReal (ρ y * Bsq basisIdx y) ∂μ) ≤
      ∫⁻ y, ENNReal.ofReal CE * ENNReal.ofReal (ρ y * Asq y) ∂μ := by
    refine MeasureTheory.setLIntegral_mono_ae' h_meas_set ?_
    exact ae_of_all _ (fun y hy => h_pt y hy)
  have h_pull_const :
      (∫⁻ y, ENNReal.ofReal CE * ENNReal.ofReal (ρ y * Asq y) ∂μ) =
        ENNReal.ofReal CE * ∫⁻ y, ENNReal.ofReal (ρ y * Asq y) ∂μ :=
    MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  exact h_swap_sum.trans_le (h_pt_le.trans_eq h_pull_const)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_tensorPouSobolevHsNorm_le_mul_tensorPouSobolevNorm
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : SmoothCcTensor g r s,
        (tensorPouSobolevHsNorm (I := I) (M := M) g k T).toReal ≤
          C * (tensorPouSobolevNorm (I := I) (M := M) g k T).toReal := by
  classical
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hn_nn : 0 ≤ n := by
    rw [hn_def]; exact Nat.cast_nonneg _
  set Msym : ℝ :=
    ‖((toEuclidean (E := E)).symm :
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ with hMsym_def
  have hMsym_nn : 0 ≤ Msym := norm_nonneg _
  set D : ℝ := (1 + n ^ (2 * k)) * (1 + Msym ^ (4 * k)) with hD_def
  have hD_nn : 0 ≤ D := by
    have h1 : (0 : ℝ) ≤ 1 + n ^ (2 * k) := by
      have hpos : (0 : ℝ) ≤ n ^ (2 * k) := pow_nonneg hn_nn _
      linarith
    have h2 : (0 : ℝ) ≤ 1 + Msym ^ (4 * k) := by
      have hpos : (0 : ℝ) ≤ Msym ^ (4 * k) := pow_nonneg hMsym_nn _
      linarith
    exact mul_nonneg h1 h2
  have hD_dom : ∀ j ∈ Finset.range (2 * k + 1),
      n ^ j * Msym ^ (2 * j) ≤ D := by
    intro j hj
    have hj_le : j ≤ 2 * k := by
      have : j < 2 * k + 1 := Finset.mem_range.mp hj
      omega
    have h_n_dom : n ^ j ≤ 1 + n ^ (2 * k) := by
      by_cases h_n_ge_one : 1 ≤ n
      · have h1 : n ^ j ≤ n ^ (2 * k) :=
          pow_le_pow_right₀ h_n_ge_one hj_le
        have hpos : (0 : ℝ) ≤ n ^ (2 * k) := pow_nonneg hn_nn _
        linarith
      · have h_n_lt : n < 1 := lt_of_not_ge h_n_ge_one
        have h_le_one : n ^ j ≤ 1 := pow_le_one₀ hn_nn (le_of_lt h_n_lt)
        have hpos : (0 : ℝ) ≤ n ^ (2 * k) := pow_nonneg hn_nn _
        linarith
    have h_Msym_dom : Msym ^ (2 * j) ≤ 1 + Msym ^ (4 * k) := by
      by_cases h_M_ge_one : 1 ≤ Msym
      · have h2j_le_4k : 2 * j ≤ 4 * k := by omega
        have h1 : Msym ^ (2 * j) ≤ Msym ^ (4 * k) :=
          pow_le_pow_right₀ h_M_ge_one h2j_le_4k
        have hpos : (0 : ℝ) ≤ Msym ^ (4 * k) := pow_nonneg hMsym_nn _
        linarith
      · have h_M_lt : Msym < 1 := lt_of_not_ge h_M_ge_one
        have h_le_one : Msym ^ (2 * j) ≤ 1 :=
          pow_le_one₀ hMsym_nn (le_of_lt h_M_lt)
        have hpos : (0 : ℝ) ≤ Msym ^ (4 * k) := pow_nonneg hMsym_nn _
        linarith
    have h_nj_nn : (0 : ℝ) ≤ n ^ j := pow_nonneg hn_nn _
    have h_Mj_nn : (0 : ℝ) ≤ Msym ^ (2 * j) := pow_nonneg hMsym_nn _
    have h_1pn_nn : (0 : ℝ) ≤ 1 + n ^ (2 * k) := by
      have := pow_nonneg hn_nn (2 * k); linarith
    have h_1pM_nn : (0 : ℝ) ≤ 1 + Msym ^ (4 * k) := by
      have := pow_nonneg hMsym_nn (4 * k); linarith
    calc n ^ j * Msym ^ (2 * j)
        ≤ (1 + n ^ (2 * k)) * Msym ^ (2 * j) :=
          mul_le_mul_of_nonneg_right h_n_dom h_Mj_nn
      _ ≤ (1 + n ^ (2 * k)) * (1 + Msym ^ (4 * k)) :=
          mul_le_mul_of_nonneg_left h_Msym_dom h_1pn_nn
  refine ⟨Real.sqrt D, Real.sqrt_nonneg _, ?_⟩
  intro T
  have hpou_ne_top :
      tensorPouSobolevNorm (I := I) (M := M) g k T ≠ ⊤ :=
    DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.tensorPouSobolevNorm_ne_top
      (I := I) (M := M) g k T
  rw [tensorPouSobolevNorm_eq, tensorPouSobolevHsNorm_eq]
  set tsumPou : ℝ≥0∞ :=
    ∑' α : M,
      ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
        ∑ j ∈ Finset.range (2 * k + 1),
          ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α
                        IJ.1 IJ.2
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2)
            ∂(volume :
              Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    with htsumPou_def
  set tsumHs : ℝ≥0∞ :=
    ∑' α : M,
      ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
        ∑ j ∈ Finset.range (2 * k + 1),
          ∑ basisIdx : Fin j → Fin (Module.finrank ℝ E),
            ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  |(iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s T α
                            IJ.1 IJ.2
                          ∘ (extChartAt I α).symm
                          ∘ (toEuclidean (E := E)).symm)
                        y)
                      (fun i => EuclideanSpace.basisFun
                        (Fin (Module.finrank ℝ E)) ℝ (basisIdx i))| ^ 2)
              ∂(volume :
                Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    with htsumHs_def
  have h_main : tsumHs ≤ ENNReal.ofReal D * tsumPou := by
    rw [htsumHs_def, htsumPou_def]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum (fun α => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun IJ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    exact per_alpha_j_basis_integral_bound
      (I := I) (M := M) g r s T α IJ.1 IJ.2 j D (hD_dom j hj) hD_nn
  have h_rpow_le : tsumHs ^ (1 / 2 : ℝ) ≤
      (ENNReal.ofReal D * tsumPou) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow h_main (by norm_num)
  have h_split :
      (ENNReal.ofReal D * tsumPou) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt D) * tsumPou ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1 / 2)]
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg hD_nn (by norm_num : (0:ℝ) ≤ 1 / 2)]
    rw [← Real.sqrt_eq_rpow]
  rw [h_split] at h_rpow_le
  have h_tsumPou_ne_top : tsumPou ≠ ⊤ := by
    have hpou_lt_top : tensorPouSobolevNorm (I := I) (M := M) g k T < ⊤ :=
      lt_of_le_of_ne le_top hpou_ne_top
    rw [tensorPouSobolevNorm_eq, ← htsumPou_def] at hpou_lt_top
    intro h_top
    rw [h_top] at hpou_lt_top
    have hrw := ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1/2)
    rw [hrw] at hpou_lt_top
    exact hpou_lt_top.ne rfl
  have h_RHS_split_ne_top :
      ENNReal.ofReal (Real.sqrt D) * tsumPou ^ (1 / 2 : ℝ) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
      h_tsumPou_ne_top).ne
  have h_toReal_mono :
      (tsumHs ^ (1 / 2 : ℝ)).toReal ≤
        (ENNReal.ofReal (Real.sqrt D) * tsumPou ^ (1 / 2 : ℝ)).toReal :=
    ENNReal.toReal_mono h_RHS_split_ne_top h_rpow_le
  calc (tsumHs ^ (1 / 2 : ℝ)).toReal
      ≤ (ENNReal.ofReal (Real.sqrt D) * tsumPou ^ (1 / 2 : ℝ)).toReal :=
        h_toReal_mono
    _ = (ENNReal.ofReal (Real.sqrt D)).toReal * (tsumPou ^ (1 / 2 : ℝ)).toReal := by
        rw [ENNReal.toReal_mul]
    _ = Real.sqrt D * (tsumPou ^ (1 / 2 : ℝ)).toReal := by
        rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

end DifferentialGeometry.Analysis.Sobolev.HebeyBlock
