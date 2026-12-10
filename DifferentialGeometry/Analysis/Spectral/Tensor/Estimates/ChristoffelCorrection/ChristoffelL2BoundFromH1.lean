module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.ChristoffelCorrectionL2Bound
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl.Defs
public import DifferentialGeometry.Analysis.Integration.L2.SquareRootBound

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise
  tensorInnerPointwise_nonneg)
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance ChristoffelL2BoundFromH1.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartPou_mul_chart_christoffel_correction_sum_sq_le_const_mul_tensorInnerPointwise
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (X : Π b' : M, TangentSpace I b')
    {M_F : ℝ}
    (hM_F_input : ∀ (S : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ k : Fin r,
          ‖chartTensorRSInputSlotCorrection (I := I) r s g α
              (fun b' => S.toSection b') X b k‖ ≤
            M_F * ‖S.toSection b‖)
    (hM_F_output : ∀ (S : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ l : Fin s,
          ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
              (fun b' => S.toSection b') X b l‖ ≤
            M_F * ‖S.toSection b‖)
    {K_S : ℝ} (hK_S_nn : 0 ≤ K_S)
    (hK_S_bound : ∀ (S : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ‖S.toSection b‖ ^ 2 ≤
          K_S * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s) (b : M),
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b ^ 2 *
            ((∑ k : Fin r,
                ‖chartTensorRSInputSlotCorrection (I := I) r s g α
                    (fun b' => S.toSection b') X b k‖ ^ 2) +
              (∑ l : Fin s,
                ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
                    (fun b' => S.toSection b') X b l‖ ^ 2)) ≤
          C * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b) := by
  classical
  obtain ⟨C, hC_nn, h_sum⟩ :=
    exists_sum_chart_christoffel_correction_norm_sq_le_const_mul_tensorInnerPointwise_on_pouTsupport
      (I := I) (M := M) g r s α X M_F hM_F_input hM_F_output K_S hK_S_nn
      hK_S_bound
  refine ⟨C, hC_nn, ?_⟩
  intro S b
  set ρ : M → ℝ := fun x : M =>
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x with hρ_def
  set SumSq : ℝ :=
    (∑ k : Fin r,
        ‖chartTensorRSInputSlotCorrection (I := I) r s g α
            (fun b' => S.toSection b') X b k‖ ^ 2) +
      (∑ l : Fin s,
        ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
            (fun b' => S.toSection b') X b l‖ ^ 2) with hSumSq_def
  set Q : ℝ := tensorInnerPointwise (I := I) (M := M) g r s b
    (S.toFun b) (S.toFun b) with hQ_def
  have hSumSq_nn : 0 ≤ SumSq := by
    rw [hSumSq_def]
    refine add_nonneg ?_ ?_
    · refine Finset.sum_nonneg ?_
      intro k _
      exact sq_nonneg _
    · refine Finset.sum_nonneg ?_
      intro l _
      exact sq_nonneg _
  have hQ_nn : 0 ≤ Q := by
    rw [hQ_def]
    exact tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _
  by_cases hb : b ∈ tsupport ρ
  · have hρ_nn : 0 ≤ ρ b := (chartAtlasPOU I M).nonneg α b
    have hρ_le_one : ρ b ≤ 1 := (chartAtlasPOU I M).le_one α b
    have hρ_sq_le_one : ρ b ^ 2 ≤ 1 := by
      have hsq : ρ b * ρ b ≤ 1 * 1 :=
        mul_le_mul hρ_le_one hρ_le_one hρ_nn (by linarith)
      have hsq' : ρ b * ρ b ≤ 1 := by linarith
      rw [sq]; exact hsq'
    have hSumSq_le : SumSq ≤ C * Q := by
      rw [hSumSq_def, hQ_def]
      exact h_sum S hb
    have hCQ_nn : 0 ≤ C * Q := mul_nonneg hC_nn hQ_nn
    calc ρ b ^ 2 * SumSq
        ≤ 1 * (C * Q) :=
          mul_le_mul hρ_sq_le_one hSumSq_le hSumSq_nn (by linarith)
      _ = C * Q := one_mul _
  · have hρ_zero : ρ b = 0 := by
      by_contra hne
      exact hb (subset_tsupport _ hne)
    have hLHS_zero : ρ b ^ 2 * SumSq = 0 := by
      rw [hρ_zero]; ring
    rw [hLHS_zero]
    exact mul_nonneg hC_nn hQ_nn

private lemma coe_nnnorm_eq_ofReal_norm {X : Type*} [SeminormedAddCommGroup X]
    (x : X) :
    (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖x‖ := by
  rw [show ((‖x‖₊ : ℝ≥0∞)) = ‖x‖ₑ from (eNorm_eq_nnNorm x).symm,
    ← ofReal_norm x]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma integral_tensorInnerPointwise_diagonal_le_h1NormSq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) :
    ∫ b, tensorInnerPointwise (I := I) (M := M) g r s b
        (S.toCcTensor.toFun b) (S.toCcTensor.toFun b)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ‖S‖ ^ 2 := by
  classical
  have h_l2_eq :
      ∫ b, tensorInnerPointwise (I := I) (M := M) g r s b
          (S.toCcTensor.toFun b) (S.toCcTensor.toFun b)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s
          S.toCcTensor.toFun S.toCcTensor.toFun := rfl
  rw [h_l2_eq]
  have h_l2_norm_sq :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s
          S.toCcTensor.toFun S.toCcTensor.toFun =
        ‖S.toCcTensor‖ ^ 2 :=
    (Variational.H1Compl.norm_sq_eq_inner_self (I := I) (M := M) S.toCcTensor).symm
  rw [h_l2_norm_sq]
  exact Variational.SmoothCcTensorH1.l2NormSq_le_h1NormSq (I := I) (M := M) S

private lemma eLpNorm_two_le_ofReal_sqrt_mul
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f q : α → ℝ}
    {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hf : AEStronglyMeasurable f μ) (hq : Integrable q μ)
    (hq_nn : ∀ x, 0 ≤ q x) (hpt : ∀ x, f x ^ 2 ≤ C * q x)
    (hint : ∫ x, q x ∂μ ≤ N ^ 2) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt C) * ENNReal.ofReal N :=
  eLpNorm_two_le_sqrt_mul_of_sq_le_mul hC hN hf hq hq_nn hpt hint

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_eLpNorm_chartPou_mul_sqrt_chart_christoffel_correction_le_const_mul_h1Norm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (X : Π b' : M, TangentSpace I b')
    (hInput_meas : ∀ (S : SmoothCcTensor g r s) (k : Fin r),
      AEStronglyMeasurable
        (fun b : M => TensorRSSpace.toModel
          (chartTensorRSInputSlotCorrection (I := I) r s g α
            (fun b' => S.toSection b') X b k))
        ((riemannianVolumeMeasure (I := I) (M := M) g).restrict
          (tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))))
    (hOutput_meas : ∀ (S : SmoothCcTensor g r s) (l : Fin s),
      AEStronglyMeasurable
        (fun b : M => TensorRSSpace.toModel
          (chartTensorRSOutputSlotCorrection (I := I) r s g α
            (fun b' => S.toSection b') X b l))
        ((riemannianVolumeMeasure (I := I) (M := M) g).restrict
          (tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))))
    {M_F : ℝ}
    (hM_F_input : ∀ (S : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ k : Fin r,
          ‖chartTensorRSInputSlotCorrection (I := I) r s g α
              (fun b' => S.toSection b') X b k‖ ≤
            M_F * ‖S.toSection b‖)
    (hM_F_output : ∀ (S : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∀ l : Fin s,
          ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
              (fun b' => S.toSection b') X b l‖ ≤
            M_F * ‖S.toSection b‖)
    {K_S : ℝ} (hK_S_nn : 0 ≤ K_S)
    (hK_S_bound : ∀ (S : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ‖S.toSection b‖ ^ 2 ≤
          K_S * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Variational.SmoothCcTensorH1 g r s),
        eLpNorm
            (fun b : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
                Real.sqrt
                  ((∑ k : Fin r,
                      ‖chartTensorRSInputSlotCorrection (I := I) r s g α
                          (fun b' => S.toCcTensor.toSection b') X b k‖ ^ 2) +
                    (∑ l : Fin s,
                      ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
                          (fun b' => S.toCcTensor.toSection b') X b l‖ ^ 2)))
            2 (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  obtain ⟨C, hC_nn, h_pt⟩ :=
    chartPou_mul_chart_christoffel_correction_sum_sq_le_const_mul_tensorInnerPointwise
      (I := I) (M := M) g r s α X hM_F_input hM_F_output hK_S_nn hK_S_bound
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro S
  set ρ : M → ℝ := fun x : M =>
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x with hρ_def
  set SumSq : M → ℝ := fun b : M =>
    (∑ k : Fin r,
        ‖chartTensorRSInputSlotCorrection (I := I) r s g α
            (fun b' => S.toCcTensor.toSection b') X b k‖ ^ 2) +
      (∑ l : Fin s,
        ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
            (fun b' => S.toCcTensor.toSection b') X b l‖ ^ 2) with hSumSq_def
  set f : M → ℝ := fun b : M => ρ b * Real.sqrt (SumSq b) with hf_def
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ_def
  have hSumSq_meas : AEStronglyMeasurable SumSq (μ.restrict (tsupport ρ)) := by
    apply AEStronglyMeasurable.add
    · exact Finset.aestronglyMeasurable_fun_sum Finset.univ
        (fun k _ => (hInput_meas S.toCcTensor k).norm.pow 2)
    · exact Finset.aestronglyMeasurable_fun_sum Finset.univ
        (fun l _ => (hOutput_meas S.toCcTensor l).norm.pow 2)
  have hf_ae : AEStronglyMeasurable f μ := by
    have hK_meas : MeasurableSet (tsupport ρ) := (isClosed_tsupport ρ).measurableSet
    have hf_restrict : AEStronglyMeasurable f (μ.restrict (tsupport ρ)) :=
      (chartAtlasPOU I M α).contMDiff.continuous.aestronglyMeasurable.mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hSumSq_meas)
    have hf_indicator : (tsupport ρ).indicator f = f := by
      funext b
      by_cases hb : b ∈ tsupport ρ
      · exact Set.indicator_of_mem hb f
      · have hρ_zero : ρ b = 0 := by
          by_contra hne
          exact hb (subset_tsupport ρ hne)
        simp only [Set.indicator_of_notMem hb, hf_def, hρ_zero, zero_mul]
    rw [← hf_indicator]
    exact (aestronglyMeasurable_indicator_iff hK_meas).2 hf_restrict
  have hSumSq_nn : ∀ b : M, 0 ≤ SumSq b := by
    intro b
    rw [hSumSq_def]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h_pt_sq : ∀ b : M, (f b) ^ 2 ≤
      C * tensorInnerPointwise (I := I) (M := M) g r s b
        (S.toCcTensor.toFun b) (S.toCcTensor.toFun b) := by
    intro b
    have h_eq : (f b) ^ 2 = ρ b ^ 2 * SumSq b := by
      rw [hf_def, mul_pow,
        show Real.sqrt (SumSq b) ^ 2 = SumSq b from Real.sq_sqrt (hSumSq_nn b)]
    rw [h_eq]
    exact h_pt S.toCcTensor b
  rw [coe_nnnorm_eq_ofReal_norm S]
  exact eLpNorm_two_le_ofReal_sqrt_mul hC_nn (norm_nonneg S) hf_ae
    (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) S.toCcTensor S.toCcTensor)
    (fun b => tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _)
    h_pt_sq (integral_tensorInnerPointwise_diagonal_le_h1NormSq
      (I := I) (M := M) g r s S)




end DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection

end
