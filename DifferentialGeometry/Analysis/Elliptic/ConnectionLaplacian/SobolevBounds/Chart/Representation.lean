import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.CovariantDerivative
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.SecondDerivative
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Operator.Representation
import DifferentialGeometry.Analysis.Integration.Measure.Chart.TensorPullback
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.PartitionOfUnityL2
import DifferentialGeometry.Analysis.Sobolev.Tensor.Defs
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Derivative.SobolevNorm
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Derivative.IteratedSobolevNorm
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition.TensorChartTransition
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.SlotCorrection.FirstDerivative
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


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

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem reprNormSq_le_sum_components_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M) (b : M) :
    ‖tensorRSChartESectionRepr (I := I) r s α
        (fun y : M => T.toSection y) b‖ ^ 2 ≤
      ((Finset.univ : Finset
            ((Fin r → Fin (Module.finrank ℝ E)) ×
             (Fin s → Fin (Module.finrank ℝ E)))).card : ℝ) *
        (tensorChartBasisNormConstant (E := E) r s) ^ 2 *
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx b) ^ 2 := by
  classical
  set Bnorm : ℝ := tensorChartBasisNormConstant (E := E) r s with hBnorm_def
  have hBnorm_nn : 0 ≤ Bnorm := tensorChartBasisNormConstant_nonneg (E := E) r s
  have h_lin := reprNorm_le_sum_components (I := I) (M := M) g r s T α b
  set V : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E))) := Finset.univ with hV_def
  have hprod : V = (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))) ×ˢ
      (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))) :=
    Finset.univ_product_univ.symm
  have h_rhs_rewrite : (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          |tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx b| * Bnorm) =
      (∑ p ∈ V,
        |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b|) * Bnorm := by
    rw [Finset.sum_mul, hprod, Finset.sum_product
      (f := fun p : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)) =>
        |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b| * Bnorm)]
  rw [hBnorm_def.symm] at h_lin
  rw [h_rhs_rewrite] at h_lin
  have h_sum_nn : 0 ≤ (∑ p ∈ V,
      |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b|) :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h_rhs_nn : 0 ≤ (∑ p ∈ V,
      |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b|) * Bnorm :=
    mul_nonneg h_sum_nn hBnorm_nn
  have h_norm_sq : ‖tensorRSChartESectionRepr (I := I) r s α
      (fun y : M => T.toSection y) b‖ ^ 2 ≤
      ((∑ p ∈ V,
          |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b|) *
        Bnorm) ^ 2 := by
    have := mul_le_mul h_lin h_lin (norm_nonneg _) h_rhs_nn
    simpa [sq] using this
  have hCS : (∑ p ∈ V,
        |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b|) ^ 2 ≤
      (V.card : ℝ) *
        ∑ p ∈ V,
          (tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b) ^ 2 := by
    have hbase := Finset.sum_mul_sq_le_sq_mul_sq V
      (fun _ : _ × _ => (1 : ℝ))
      (fun p => |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b|)
    simp only [one_mul, one_pow] at hbase
    have h_sum_one : (∑ _p ∈ V, (1 : ℝ)) = (V.card : ℝ) := by
      simp
    rw [show (∑ p ∈ V,
          |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b| ^ 2) =
        ∑ p ∈ V,
          (tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b) ^ 2 from
      Finset.sum_congr rfl (fun _ _ => by rw [sq_abs]), h_sum_one] at hbase
    exact hbase
  set sumSq : ℝ := ∑ p ∈ V,
    (tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b) ^ 2
  have h_sumSq_nn : 0 ≤ sumSq :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h_combined : ‖tensorRSChartESectionRepr (I := I) r s α
      (fun y : M => T.toSection y) b‖ ^ 2 ≤
      (V.card : ℝ) * Bnorm ^ 2 * sumSq := by
    have h_sq_eq : ((∑ p ∈ V,
        |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b|) *
        Bnorm) ^ 2 = (∑ p ∈ V,
          |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b|) ^ 2 *
        Bnorm ^ 2 := by ring
    rw [h_sq_eq] at h_norm_sq
    have h_mul := mul_le_mul_of_nonneg_right hCS (sq_nonneg Bnorm)
    have h_bound : (∑ p ∈ V,
            |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b|) ^ 2 *
          Bnorm ^ 2 ≤ (V.card : ℝ) * sumSq * Bnorm ^ 2 := h_mul
    calc ‖tensorRSChartESectionRepr (I := I) r s α
            (fun y : M => T.toSection y) b‖ ^ 2
        ≤ (∑ p ∈ V,
            |tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b|) ^ 2 *
            Bnorm ^ 2 := h_norm_sq
      _ ≤ (V.card : ℝ) * sumSq * Bnorm ^ 2 := h_bound
      _ = (V.card : ℝ) * Bnorm ^ 2 * sumSq := by ring
  have h_sumSq_eq : sumSq = ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx b) ^ 2 := by
    change (∑ p ∈ V, _) = _
    rw [hprod, Finset.sum_product
      (f := fun p : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)) =>
        (tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2 b) ^ 2)]
  rw [h_sumSq_eq] at h_combined
  exact h_combined

private lemma sq_eLpNorm_two_eq_lintegral_enorm_sq
    {α : Type*} {_ : MeasurableSpace α} (f : α → ℝ) (μ : Measure α)
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f 2 μ) ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  classical
  have h_rpow : eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ^
      (1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ) (f := f)
      (by norm_num) (by norm_num) hf
  have h_two_toReal : ((2 : ℝ≥0∞)).toReal = (2 : ℝ) := by norm_num
  rw [h_rpow, h_two_toReal]
  set I : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ with hI_def
  have hI_eq : I = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    refine lintegral_congr ?_
    intro x
    rw [show ‖f x‖ₑ ^ (2 : ℝ) = ‖f x‖ₑ ^ ((2 : ℕ) : ℝ) from by norm_num,
      ENNReal.rpow_natCast]
  have h_step1 : (I ^ ((1 : ℝ) / 2)) ^ 2 = (I ^ ((1 : ℝ) / 2)) ^ ((2 : ℕ) : ℝ) := by
    rw [ENNReal.rpow_natCast]
  rw [h_step1]
  rw [← ENNReal.rpow_mul]
  have h_eq : ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h_eq, ENNReal.rpow_one, hI_eq]

private lemma ofReal_mul_sq_le_const_sum_sq
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K ρ v : ℝ) (f : ι → κ → ℝ) (hK : 0 ≤ K)
    (hv : v ^ 2 ≤ K * ∑ i, ∑ j, (f i j) ^ 2) :
    ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal (v ^ 2) ≤
      ENNReal.ofReal K * ∑ i, ∑ j, ENNReal.ofReal ((ρ * f i j) ^ 2) := by
  classical
  rw [← ENNReal.ofReal_mul (sq_nonneg ρ)]
  have hscale := mul_le_mul_of_nonneg_left hv (sq_nonneg ρ)
  have hdistrib : ρ ^ 2 * (K * ∑ i, ∑ j, (f i j) ^ 2) =
      K * ∑ i, ∑ j, (ρ * f i j) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring
  rw [hdistrib] at hscale
  refine (ENNReal.ofReal_le_ofReal hscale).trans_eq ?_
  rw [ENNReal.ofReal_mul hK,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)

private lemma lintegral_ofReal_sq_eq_sq_eLpNorm_two
    {X : Type*} [MeasurableSpace X] (f : X → ℝ) (μ : Measure X)
    (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ) = (eLpNorm f 2 μ) ^ 2 := by
  rw [sq_eLpNorm_two_eq_lintegral_enorm_sq f μ hf]
  refine lintegral_congr (fun x => ?_)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
    Real.norm_eq_abs, sq_abs]

private lemma setLIntegral_le_const_sum_sq_eLpNorm_two
    {X ι κ : Type*} [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (S : Set X) (μ : Measure X) (hS : MeasurableSet S)
    (lhs : X → ℝ≥0∞) (f : ι → κ → X → ℝ) (K : ℝ)
    (hf : ∀ i j, Measurable (f i j))
    (hbound : ∀ x ∈ S, lhs x ≤
      ENNReal.ofReal K * ∑ i, ∑ j, ENNReal.ofReal ((f i j x) ^ 2)) :
    (∫⁻ x in S, lhs x ∂μ) ≤
      ENNReal.ofReal K * ∑ i, ∑ j, (eLpNorm (f i j) 2 (μ.restrict S)) ^ 2 := by
  classical
  have hsq : ∀ i j, Measurable (fun x => ENNReal.ofReal ((f i j x) ^ 2)) :=
    fun i j => ENNReal.measurable_ofReal.comp
      ((continuous_pow 2).measurable.comp (hf i j))
  have hint := setLIntegral_mono_ae' (μ := μ) hS
    (Filter.Eventually.of_forall (fun x hx => hbound x hx))
  rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hint
  have hsum : (∫⁻ x in S, (∑ i, ∑ j, ENNReal.ofReal ((f i j x) ^ 2)) ∂μ) =
      ∑ i, ∑ j, (eLpNorm (f i j) 2 (μ.restrict S)) ^ 2 := by
    rw [MeasureTheory.lintegral_finsetSum _
      (fun i _ => Finset.measurable_sum _ (fun j _ => hsq i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.lintegral_finsetSum _ (fun j _ => hsq i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact lintegral_ofReal_sq_eq_sq_eLpNorm_two (f i j) (μ.restrict S)
      (hf i j).aestronglyMeasurable
  rw [hsum] at hint
  exact hint

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartTargetPouWeightedL2NormSq_repr_le_sum_chartComp_L2NormSq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g r s),
        ∫⁻ y in chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) *
              ENNReal.ofReal
                (‖tensorRSChartESectionRepr (I := I) r s α
                    (fun z : M => T.toSection z)
                    ((extChartAt I α).symm
                      ((toEuclidean (E := E)).symm y))‖ ^ 2)
            ∂(volume : Measure EuclN) ≤
          ENNReal.ofReal K *
            ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
              ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                (iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 0 2
                  (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
                  (chartTargetEuclid (I := I) (M := M) α)) ^ 2 := by
  classical
  set Bnorm : ℝ := tensorChartBasisNormConstant (E := E) r s with hBnorm_def
  have hBnorm_nn : 0 ≤ Bnorm := tensorChartBasisNormConstant_nonneg (E := E) r s
  set V : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E))) := Finset.univ with hV_def
  set N : ℝ := (V.card : ℝ) with hN_def
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨N * Bnorm ^ 2, mul_nonneg hN_nn (sq_nonneg _), ?_⟩
  intro T
  set sym : EuclN → M := fun y : EuclN =>
    (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hsym_def
  set lhsIntegrand : EuclN → ℝ≥0∞ := fun y : EuclN =>
    ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) (sym y)) ^ 2) *
      ENNReal.ofReal
        (‖tensorRSChartESectionRepr (I := I) r s α
            (fun z : M => T.toSection z) (sym y)‖ ^ 2) with hlhs_def
  set rhsIntegrand : (Fin r → Fin (Module.finrank ℝ E)) →
      (Fin s → Fin (Module.finrank ℝ E)) → EuclN → ℝ≥0∞ :=
    fun Idx Jdx y =>
      ENNReal.ofReal
        ((tensorChartComp (I := I) (M := M) g r s T α Idx Jdx y) ^ 2)
    with hrhs_def
  have h_pt : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      lhsIntegrand y ≤ ENNReal.ofReal (N * Bnorm ^ 2) *
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            rhsIntegrand Idx Jdx y := by
    intro y hy
    have hbound := ofReal_mul_sq_le_const_sum_sq (N * Bnorm ^ 2)
      ((chartAtlasPOU I M α : M → ℝ) (sym y))
      ‖tensorRSChartESectionRepr (I := I) r s α
        (fun z : M => T.toSection z) (sym y)‖
      (fun Idx Jdx =>
        tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx (sym y))
      (mul_nonneg hN_nn (sq_nonneg _))
      (reprNormSq_le_sum_components_sq (I := I) (M := M) g r s T α (sym y))
    change lhsIntegrand y ≤ _ at hbound
    refine hbound.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl (fun Idx _ => ?_)
    refine Finset.sum_congr rfl (fun Jdx _ => ?_)
    change ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ) (sym y) *
          tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx (sym y)) ^ 2) =
      ENNReal.ofReal ((tensorChartComp (I := I) (M := M) g r s T α Idx Jdx y) ^ 2)
    rw [tensorChartComp_apply_of_mem (I := I) (M := M) g r s T α Idx Jdx hy]
    rfl
  have hint := setLIntegral_le_const_sum_sq_eLpNorm_two
    (chartTargetEuclid (I := I) (M := M) α) (volume : Measure EuclN)
    (chartTargetEuclid_measurableSet (I := I) (M := M) α) lhsIntegrand
    (fun Idx Jdx => tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
    (N * Bnorm ^ 2)
    (fun Idx Jdx =>
      (tensorChartComp_continuous (I := I) (M := M) g r s T α Idx Jdx).measurable)
    h_pt
  have hnorm : ∀ Idx Jdx,
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 0 2
        (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)
        (chartTargetEuclid (I := I) (M := M) α) =
      eLpNorm (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx) 2
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
    fun Idx Jdx => wkpNorm_zero (d := Module.finrank ℝ E) 2 _ _
  change (∫⁻ y in chartTargetEuclid (I := I) (M := M) α, lhsIntegrand y
    ∂(volume : Measure EuclN)) ≤ _
  simpa only [hnorm] using hint

end Elliptic
end Analysis
end DifferentialGeometry

end
