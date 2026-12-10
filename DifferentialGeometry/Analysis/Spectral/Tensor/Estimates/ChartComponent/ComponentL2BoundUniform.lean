module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.NormComparison
public import DifferentialGeometry.Analysis.Spectral.Tensor.TrivProj.ChartTwistIdentity
public import DifferentialGeometry.Analysis.Integration.L2.SquareRootBound

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise
  tensorInnerPointwise_nonneg)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartTensorInner_tensorTrivProj_eq_tensorInner_toFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α b)
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α b) =
      tensorInnerPointwise (I := I) (M := M) g r s b
        (S.toFun b) (S.toFun b) := by
  classical
  rw [ChartTensor.Inner.chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
    (I := I) (M := M) g r s α hb _ _]
  rw [TrivProj.tensorTrivProj_eq_chartRSTwistInv_toFun (I := I) (M := M) g r s α S hb]
  rw [ChartTensor.InnerBounds.chartRSTwist_chartRSTwistInv (I := I) (M := M) α hb r s (S.toFun b)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorTrivProj_norm_sq_le_const_mul_tensorInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) (b : M),
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
          ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α b‖ ^ 2 ≤
            K * tensorInnerPointwise (I := I) (M := M) g r s b
              (S.toFun b) (S.toFun b) := by
  classical
  obtain ⟨K, hK_nn, h_norm⟩ :=
    NormEstimates.chartTrivializationNorm_le_const_mul_chartTensorInnerPointwise_rs_model_on_pouTsupport
      (I := I) (M := M) (E := E) g r s α
  refine ⟨K, hK_nn, ?_⟩
  intro S b hb
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) (M := M) α hb
  have h := h_norm b hb (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α b)
  rwa [chartTensorInner_tensorTrivProj_eq_tensorInner_toFun
    (I := I) (M := M) g r s α S hb_base] at h

noncomputable def chartComponentProjectionUniformBound (r s : ℕ) : ℝ :=
  ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
    ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s p.1 p.2‖

omit [NeZero (Module.finrank ℝ E)] in
lemma chartComponentProjectionUniformBound_nonneg (r s : ℕ) :
    0 ≤ chartComponentProjectionUniformBound (E := E) r s :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

omit [NeZero (Module.finrank ℝ E)] in
lemma tensorChartComponentProjection_norm_le_uniform (r s : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx‖ ≤
      chartComponentProjectionUniformBound (E := E) r s := by
  classical
  set V : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E))) := Finset.univ
  have hmem : (Idx, Jdx) ∈ V := Finset.mem_univ _
  have h_split :
      chartComponentProjectionUniformBound (E := E) r s =
        ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx‖ +
          ∑ p ∈ V.erase (Idx, Jdx),
            ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s p.1 p.2‖ := by
    unfold chartComponentProjectionUniformBound
    rw [← Finset.sum_erase_add _ _ hmem, add_comm]
  rw [h_split]
  have h_rest_nn :
      0 ≤ ∑ p ∈ V.erase (Idx, Jdx),
        ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s p.1 p.2‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  linarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorChartComponentScalar_sq_le_const_mul_tensorInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Integration.L2.SmoothSections.SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E))
        (b : M),
        (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx b) ^ 2 ≤
          C * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b) := by
  classical
  obtain ⟨K, hK_nn, h_norm⟩ :=
    tensorTrivProj_norm_sq_le_const_mul_tensorInner
      (I := I) (M := M) (E := E) g r s α
  set C_proj : ℝ := chartComponentProjectionUniformBound (E := E) r s
  have hC_proj_nn : 0 ≤ C_proj :=
    chartComponentProjectionUniformBound_nonneg (E := E) r s
  refine ⟨C_proj ^ 2 * K, mul_nonneg (sq_nonneg _) hK_nn, ?_⟩
  intro S Idx Jdx b
  set ρ : M → ℝ := fun x : M =>
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x
  set T : TensorRSModel r s ℝ E :=
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α b
  set P_IJ : TensorRSModel r s ℝ E →L[ℝ] ℝ :=
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx
  have hQ_nn : 0 ≤ tensorInnerPointwise (I := I) (M := M) g r s b
      (S.toFun b) (S.toFun b) :=
    tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _
  have hsc_eq : tensorChartComponentScalar (I := I) (M := M)
      g r s S α Idx Jdx b = ρ b * P_IJ T := rfl
  by_cases hb : b ∈ tsupport ρ
  · have hρ_nn : 0 ≤ ρ b := (chartAtlasPOU I M).nonneg α b
    have hρ_le_one : ρ b ≤ 1 := (chartAtlasPOU I M).le_one α b
    have h_proj_le : ‖P_IJ T‖ ≤ C_proj * ‖T‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right
          (tensorChartComponentProjection_norm_le_uniform (E := E) r s Idx Jdx)
          (norm_nonneg _))
    have h_proj_sq_le : (P_IJ T) ^ 2 ≤ C_proj ^ 2 * ‖T‖ ^ 2 := by
      have h_abs : (P_IJ T) ^ 2 = ‖P_IJ T‖ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
      rw [h_abs]
      have hsq := mul_self_le_mul_self (norm_nonneg _) h_proj_le
      have h_rhs : (C_proj * ‖T‖) * (C_proj * ‖T‖) = C_proj ^ 2 * ‖T‖ ^ 2 := by
        ring
      have h_lhs : ‖P_IJ T‖ * ‖P_IJ T‖ = ‖P_IJ T‖ ^ 2 := by rw [sq]
      linarith [hsq, h_lhs.symm.le, h_rhs.symm.le, h_lhs.le, h_rhs.le]
    have h_triv_sq_le : ‖T‖ ^ 2 ≤ K *
        tensorInnerPointwise (I := I) (M := M) g r s b
          (S.toFun b) (S.toFun b) := h_norm S b hb
    have hC_proj_sq_nn : 0 ≤ C_proj ^ 2 := sq_nonneg _
    have h_chain_sq : (P_IJ T) ^ 2 ≤
        C_proj ^ 2 *
          (K * tensorInnerPointwise (I := I) (M := M) g r s b
              (S.toFun b) (S.toFun b)) := by
      have h_mul := mul_le_mul_of_nonneg_left h_triv_sq_le hC_proj_sq_nn
      exact h_proj_sq_le.trans h_mul
    have h_ρ_sq_le_one : ρ b ^ 2 ≤ 1 := by
      have h := mul_le_mul hρ_le_one hρ_le_one hρ_nn (by linarith)
      rw [sq]; linarith
    have h_KQ_nn : 0 ≤
        K * tensorInnerPointwise (I := I) (M := M) g r s b
          (S.toFun b) (S.toFun b) := mul_nonneg hK_nn hQ_nn
    have h_rhs_inner_nn : 0 ≤
        C_proj ^ 2 *
          (K * tensorInnerPointwise (I := I) (M := M) g r s b
              (S.toFun b) (S.toFun b)) :=
      mul_nonneg hC_proj_sq_nn h_KQ_nn
    have h_factored : ρ b ^ 2 * (P_IJ T) ^ 2 ≤
        1 *
          (C_proj ^ 2 *
            (K * tensorInnerPointwise (I := I) (M := M) g r s b
                (S.toFun b) (S.toFun b))) :=
      mul_le_mul h_ρ_sq_le_one h_chain_sq (sq_nonneg _) (by linarith)
    rw [hsc_eq, mul_pow]
    have h_rhs_rearr :
        1 *
          (C_proj ^ 2 *
            (K * tensorInnerPointwise (I := I) (M := M) g r s b
                (S.toFun b) (S.toFun b))) =
          C_proj ^ 2 * K *
            tensorInnerPointwise (I := I) (M := M) g r s b
              (S.toFun b) (S.toFun b) := by ring
    linarith [h_factored, h_rhs_rearr.le, h_rhs_rearr.symm.le]
  · have hρ_zero : ρ b = 0 := by
      by_contra hne
      exact hb (subset_tsupport _ hne)
    rw [hsc_eq, hρ_zero, zero_mul]
    have hC_sq_nn : 0 ≤ C_proj ^ 2 := sq_nonneg _
    have h_KQ_nn : 0 ≤ K * tensorInnerPointwise (I := I) (M := M) g r s b
        (S.toFun b) (S.toFun b) := mul_nonneg hK_nn hQ_nn
    have h_RHS_nn : 0 ≤ C_proj ^ 2 * K *
        tensorInnerPointwise (I := I) (M := M) g r s b
          (S.toFun b) (S.toFun b) := by
      have := mul_nonneg hC_sq_nn h_KQ_nn
      have heq : C_proj ^ 2 * K *
          tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b) =
          C_proj ^ 2 *
            (K * tensorInnerPointwise (I := I) (M := M) g r s b
              (S.toFun b) (S.toFun b)) := by ring
      linarith [heq.le, heq.symm.le]
    have hzero_sq : (0 : ℝ) ^ 2 = 0 := by ring
    rw [hzero_sq]
    exact h_RHS_nn

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma tensorChartComponentRaw_sq_le_const_mul_tensorInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Integration.L2.SmoothSections.SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E))
        (b : M),
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx b) ^ 2 ≤
          C * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b) := by
  classical
  obtain ⟨K, hK_nn, h_norm⟩ :=
    tensorTrivProj_norm_sq_le_const_mul_tensorInner
      (I := I) (M := M) (E := E) g r s α
  set C_proj : ℝ := chartComponentProjectionUniformBound (E := E) r s
  have hC_proj_nn : 0 ≤ C_proj :=
    chartComponentProjectionUniformBound_nonneg (E := E) r s
  refine ⟨C_proj ^ 2 * K, mul_nonneg (sq_nonneg _) hK_nn, ?_⟩
  intro S Idx Jdx b hb
  set T : TensorRSModel r s ℝ E :=
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α b
  set P_IJ : TensorRSModel r s ℝ E →L[ℝ] ℝ :=
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx
  have hQ_nn : 0 ≤ tensorInnerPointwise (I := I) (M := M) g r s b
      (S.toFun b) (S.toFun b) :=
    tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _
  have hraw_eq : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
      g r s S α Idx Jdx b = P_IJ T := rfl
  have h_proj_le : ‖P_IJ T‖ ≤ C_proj * ‖T‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        (tensorChartComponentProjection_norm_le_uniform (E := E) r s Idx Jdx)
        (norm_nonneg _))
  have h_proj_sq_le : (P_IJ T) ^ 2 ≤ C_proj ^ 2 * ‖T‖ ^ 2 := by
    have h_abs : (P_IJ T) ^ 2 = ‖P_IJ T‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    rw [h_abs]
    have hsq := mul_self_le_mul_self (norm_nonneg _) h_proj_le
    have h_rhs : (C_proj * ‖T‖) * (C_proj * ‖T‖) = C_proj ^ 2 * ‖T‖ ^ 2 := by ring
    have h_lhs : ‖P_IJ T‖ * ‖P_IJ T‖ = ‖P_IJ T‖ ^ 2 := by rw [sq]
    linarith [hsq, h_lhs.symm.le, h_rhs.symm.le, h_lhs.le, h_rhs.le]
  have h_triv_sq_le : ‖T‖ ^ 2 ≤ K *
      tensorInnerPointwise (I := I) (M := M) g r s b
        (S.toFun b) (S.toFun b) := h_norm S b hb
  have hC_proj_sq_nn : 0 ≤ C_proj ^ 2 := sq_nonneg _
  have h_chain_sq : (P_IJ T) ^ 2 ≤
      C_proj ^ 2 *
        (K * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b)) :=
    h_proj_sq_le.trans (mul_le_mul_of_nonneg_left h_triv_sq_le hC_proj_sq_nn)
  rw [hraw_eq]
  have h_rhs_rearr :
      C_proj ^ 2 *
        (K * tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b)) =
        C_proj ^ 2 * K *
          tensorInnerPointwise (I := I) (M := M) g r s b
            (S.toFun b) (S.toFun b) := by ring
  linarith [h_chain_sq, h_rhs_rearr.le, h_rhs_rearr.symm.le]

private lemma eLpNorm_two_le_ofReal_sqrt
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {S : ℝ} (hS : 0 ≤ S)
    (h_sq : (eLpNorm f 2 μ) ^ 2 ≤ ENNReal.ofReal S) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt S) := by
  have h_pow : eLpNorm f 2 μ ≤ (ENNReal.ofReal S) ^ ((1 : ℝ) / 2) := by
    have h_xpow : eLpNorm f 2 μ = (eLpNorm f 2 μ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← ENNReal.rpow_natCast (eLpNorm f 2 μ) 2, ← ENNReal.rpow_mul]
      norm_num
    conv_lhs => rw [h_xpow]
    exact ENNReal.rpow_le_rpow h_sq (by norm_num)
  rw [Real.sqrt_eq_rpow]
  rw [ENNReal.ofReal_rpow_of_nonneg hS (by norm_num)] at h_pow
  exact h_pow

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma sq_eLpNorm_two_le_const_mul_tensorL2Inner
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Integration.L2.SmoothSections.SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        (eLpNorm (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx) 2
            (riemannianVolumeMeasure (I := I) (M := M) g)) ^ 2 ≤
          ENNReal.ofReal (C *
            tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun) := by
  classical
  obtain ⟨C, hC_nn, h_pt⟩ :=
    tensorChartComponentScalar_sq_le_const_mul_tensorInner
      (I := I) (M := M) (E := E) g r s α
  refine ⟨C, hC_nn, ?_⟩
  intro S Idx Jdx
  set f : M → ℝ := tensorChartComponentScalar (I := I) (M := M)
    g r s S α Idx Jdx
  set μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  have hf_meas : AEStronglyMeasurable f μ :=
    (tensorChartComponentScalar_contMDiff
      (I := I) (M := M) g r s S α Idx Jdx).continuous.aestronglyMeasurable
  have h_inner_int := Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross
    (I := I) (M := M) (g := g) (r := r) (s := s) S S
  have h_inner_nn :
      0 ≤ tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun :=
    tensorL2Inner_nonneg (I := I) (M := M) g r s S.toFun
  have h_norm_sq :
      tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun =
        (tensorL2Norm (I := I) (M := M) g r s S.toFun) ^ 2 := by
    unfold tensorL2Norm
    rw [sq, Real.mul_self_sqrt h_inner_nn]
  have h_int_le :
      ∫ b, tensorInnerPointwise (I := I) (M := M) g r s b
          (S.toFun b) (S.toFun b) ∂μ ≤
        (tensorL2Norm (I := I) (M := M) g r s S.toFun) ^ 2 := by
    rw [show (∫ b, tensorInnerPointwise (I := I) (M := M) g r s b
        (S.toFun b) (S.toFun b) ∂μ) =
        tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun from rfl, h_norm_sq]
  have hCeq :
      C * tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun =
        C * (tensorL2Norm (I := I) (M := M) g r s S.toFun) ^ 2 := by
    rw [h_norm_sq]
  rw [hCeq]
  exact sq_eLpNorm_two_le_ofReal_mul_of_sq_le_mul hC_nn
    (tensorL2Norm_nonneg (I := I) (M := M) g r s S.toFun) hf_meas
    h_inner_int
    (fun b => tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _)
    (fun b => h_pt S Idx Jdx b) h_int_le

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensorChartComponentScalar_eLpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Integration.L2.SmoothSections.SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C *
            ENNReal.ofReal
              (tensorL2Norm (I := I) (M := M) g r s S.toFun) := by
  classical
  obtain ⟨C, hC_nn, h_sq⟩ :=
    sq_eLpNorm_two_le_const_mul_tensorL2Inner
      (I := I) (M := M) (E := E) g r s α
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro S Idx Jdx
  have h_inner_nn :
      0 ≤ tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun := by
    unfold tensorL2Inner
    refine integral_nonneg ?_
    intro b
    exact tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _
  have h_norm_sq :
      tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun =
        (tensorL2Norm (I := I) (M := M) g r s S.toFun) ^ 2 := by
    unfold tensorL2Norm
    rw [sq, Real.mul_self_sqrt h_inner_nn]
  set S_total : ℝ := C *
    tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun with hS_total_def
  have hS_total_nn : 0 ≤ S_total := mul_nonneg hC_nn h_inner_nn
  have h_eLpNorm_le :=
    eLpNorm_two_le_ofReal_sqrt hS_total_nn (h_sq S Idx Jdx)
  have h_sqrt_factor :
      Real.sqrt S_total = Real.sqrt C *
        tensorL2Norm (I := I) (M := M) g r s S.toFun := by
    rw [hS_total_def, h_norm_sq, Real.sqrt_mul hC_nn,
      show (tensorL2Norm (I := I) (M := M) g r s S.toFun) ^ 2 =
        tensorL2Norm (I := I) (M := M) g r s S.toFun *
          tensorL2Norm (I := I) (M := M) g r s S.toFun from by ring,
      Real.sqrt_mul_self
        (tensorL2Norm_nonneg (I := I) (M := M) g r s S.toFun)]
  rw [h_sqrt_factor,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h_eLpNorm_le
  exact h_eLpNorm_le




end DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent

end
