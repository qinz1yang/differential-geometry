module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentL2BoundUniform
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components.ChristoffelDecomp
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivativeAgreement
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TrivializationDerivative
public import DifferentialGeometry.Analysis.Estimates.ProductBounds

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem fderiv_tensorTrivProj_pullback_apply_eq_chart_pushforward_cov
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s) (X : Π b' : M, TangentSpace I b')
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) (w : E)
    (hXb : X b = trivFromE (I := I) α b w) :
    fderiv ℝ
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α ∘ (extChartAt I α).symm)
        (extChartAt I α b) w =
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        ( chartTensorRSCovariantDerivative (I := I) r s g α
            (fun b' => S.toSection b') X b
          - (∑ k : Fin r,
              chartTensorRSInputSlotCorrection (I := I) r s g α
                (fun b' => S.toSection b') X b k)
          + (∑ l : Fin s,
              chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => S.toSection b') X b l) ) := by
  exact fderiv_trivialization_eq_covariantDerivative_add_correction
    (I := I) (M := M) g r s α S hb X w hXb

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem fderiv_tensorTrivProj_pullback_apply_eq_abstract_cov
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) (w : E)
    (hXb : X.toFun b = trivFromE (I := I) α b w) :
    fderiv ℝ
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α ∘ (extChartAt I α).symm)
        (extChartAt I α b) w =
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        ( TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
            (leviCivitaConnection (I := I) g) (fun b' => S.toSection b') b (X.toFun b)
          - (∑ k : Fin r,
              chartTensorRSInputSlotCorrection (I := I) r s g α
                (fun b' => S.toSection b') X.toFun b k)
          + (∑ l : Fin s,
              chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => S.toSection b') X.toFun b l) ) := by
  classical
  rw [fderiv_trivialization_eq_covariantDerivative_add_correction
    (I := I) (M := M) g r s α S hb X.toFun w hXb]
  have hcov_eq :
      chartTensorRSCovariantDerivative (I := I) r s g α
          (fun b' => S.toSection b') X.toFun b =
        TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g) (fun b' => S.toSection b') b (X.toFun b) :=
    chartTensorRSCovariantDerivative_eq_abstract_on_chartLeviCivitaGoodSet
      (I := I) (M := M) g r s α S.toSection X hb
  rw [hcov_eq]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem mfderiv_tensorTrivProj_apply_eq_triv_intrinsic
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (v : TangentSpace I b) :
    (mfderiv I (𝓘(ℝ, TensorRSModel r s ℝ E))
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α) b) v =
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (tensorRSIntrinsicChartCLM (I := I) r s α (fun b' => S.toSection b') b v) := by
  classical
  have hb_chart : b ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hb
  have hb_int : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hb
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  rw [ChartTensor.Components.mfderiv_tensorTrivProj_eq_chart_fderiv
    (I := I) (M := M) g r s S α hb_chart hb_int v]
  rw [fderiv_trivialization_eq_covariantDerivative_add_correction
    (I := I) (M := M) g r s α S hb (fun _ => v) (trivToE (I := I) α b v)
    ((trivializationAt E (TangentSpace (I)) (α)).symmL_continuousLinearMapAt (R := ℝ) hb_base v).symm]
  congr 1
  exact (tensorRSIntrinsicChartCLM_apply_eq_covariantDerivative_sub_corrections
    (I := I) r s g α (fun b' => S.toSection b') (fun _ => v) b).symm

omit [CompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] [T2Space M] in
theorem mfderiv_tensorTrivProj_apply_eq_chart_pushforward_cov
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (X : Π b' : M, TangentSpace I b')
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    (mfderiv I (𝓘(ℝ, TensorRSModel r s ℝ E))
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α) b) (X b) =
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        ( chartTensorRSCovariantDerivative (I := I) r s g α
            (fun b' => S.toSection b') X b
          - (∑ k : Fin r,
              chartTensorRSInputSlotCorrection (I := I) r s g α
                (fun b' => S.toSection b') X b k)
          + (∑ l : Fin s,
              chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => S.toSection b') X b l) ) := by
  classical
  have hb_chart : b ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hb
  have hb_int : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hb
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  rw [ChartTensor.Components.mfderiv_tensorTrivProj_eq_chart_fderiv
    (I := I) (M := M) g r s S α hb_chart hb_int (X b)]
  exact fderiv_trivialization_eq_covariantDerivative_add_correction
    (I := I) (M := M) g r s α S hb X (trivToE (I := I) α b (X b))
    ((trivializationAt E (TangentSpace (I)) (α)).symmL_continuousLinearMapAt (R := ℝ) hb_base (X b)).symm




end DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent

end
end

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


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
theorem fderiv_tensorChartComponentRaw_pullback_norm_sq_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) (w : E) :
    (fderiv ℝ
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx ∘
          (extChartAt I α).symm)
        (extChartAt I α b) w) ^ 2 ≤
      ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx‖ ^ 2 *
        ‖fderiv ℝ
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α ∘ (extChartAt I α).symm)
            (extChartAt I α b)‖ ^ 2 * ‖w‖ ^ 2 := by
  classical
  have hb_chart : b ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hb
  have hb_int : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hb
  have hchain := ChartTensor.Components.tensorChartComponentRaw_partial_decomp
    (I := I) (M := M) g r s α S hb_chart hb_int Idx Jdx w
  set P : TensorRSModel r s ℝ E →L[ℝ] ℝ :=
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx with hP_def
  set F : E →L[ℝ] TensorRSModel r s ℝ E :=
    fderiv ℝ
      (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α ∘ (extChartAt I α).symm)
      (extChartAt I α b) with hF_def
  have hchain' :
      fderiv ℝ
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx ∘
            (extChartAt I α).symm)
          (extChartAt I α b) w = P (F w) := hchain
  rw [hchain']
  have habs_sq : (P (F w)) ^ 2 = ‖P (F w)‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  rw [habs_sq]
  have hP_norm : ‖P (F w)‖ ≤ ‖P‖ * ‖F w‖ := P.le_opNorm (F w)
  have hF_norm : ‖F w‖ ≤ ‖F‖ * ‖w‖ := F.le_opNorm w
  have hP_nn : 0 ≤ ‖P‖ := norm_nonneg _
  have hF_nn : 0 ≤ ‖F‖ := norm_nonneg _
  have hw_nn : 0 ≤ ‖w‖ := norm_nonneg _
  have hPFw_nn : 0 ≤ ‖P (F w)‖ := norm_nonneg _
  have hcomb : ‖P (F w)‖ ≤ ‖P‖ * ‖F‖ * ‖w‖ := by
    have h1 : ‖P‖ * ‖F w‖ ≤ ‖P‖ * (‖F‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left hF_norm hP_nn
    have h2 : ‖P‖ * (‖F‖ * ‖w‖) = ‖P‖ * ‖F‖ * ‖w‖ := by ring
    linarith [hP_norm, h1, h2.le, h2.symm.le]
  have hrhs_nn : 0 ≤ ‖P‖ * ‖F‖ * ‖w‖ := by positivity
  have hsq := mul_self_le_mul_self hPFw_nn hcomb
  have hlhs_sq : ‖P (F w)‖ * ‖P (F w)‖ = ‖P (F w)‖ ^ 2 := by rw [sq]
  have hrhs_sq : (‖P‖ * ‖F‖ * ‖w‖) * (‖P‖ * ‖F‖ * ‖w‖) =
      ‖P‖ ^ 2 * ‖F‖ ^ 2 * ‖w‖ ^ 2 := by ring
  linarith [hsq, hlhs_sq.symm.le, hlhs_sq.le, hrhs_sq.symm.le, hrhs_sq.le]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem fderiv_tensorChartComponentRaw_pullback_norm_sq_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) (w : E) :
    (fderiv ℝ
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx ∘
          (extChartAt I α).symm)
        (extChartAt I α b) w) ^ 2 ≤
      (chartComponentProjectionUniformBound (E := E) r s) ^ 2 *
        ‖fderiv ℝ
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α ∘ (extChartAt I α).symm)
            (extChartAt I α b)‖ ^ 2 * ‖w‖ ^ 2 := by
  classical
  have h := fderiv_tensorChartComponentRaw_pullback_norm_sq_le
    (I := I) (M := M) g r s α S Idx Jdx hb w
  set Pnorm : ℝ := ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx‖
  set Cproj : ℝ := chartComponentProjectionUniformBound (E := E) r s
  set Fnorm : ℝ := ‖fderiv ℝ
      (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α ∘ (extChartAt I α).symm)
      (extChartAt I α b)‖
  have hP_le : Pnorm ≤ Cproj :=
    tensorChartComponentProjection_norm_le_uniform (E := E) r s Idx Jdx
  have hP_nn : 0 ≤ Pnorm := norm_nonneg _
  have hCproj_nn : 0 ≤ Cproj :=
    chartComponentProjectionUniformBound_nonneg (E := E) r s
  have hPsq_le : Pnorm ^ 2 ≤ Cproj ^ 2 := by
    have := mul_self_le_mul_self hP_nn hP_le
    have h_lhs : Pnorm * Pnorm = Pnorm ^ 2 := by rw [sq]
    have h_rhs : Cproj * Cproj = Cproj ^ 2 := by rw [sq]
    linarith [this, h_lhs.symm.le, h_lhs.le, h_rhs.symm.le, h_rhs.le]
  have hFsq_nn : 0 ≤ Fnorm ^ 2 := sq_nonneg _
  have hwsq_nn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have hrhs_le : Pnorm ^ 2 * Fnorm ^ 2 * ‖w‖ ^ 2 ≤
      Cproj ^ 2 * Fnorm ^ 2 * ‖w‖ ^ 2 := by
    have h1 : Pnorm ^ 2 * Fnorm ^ 2 ≤ Cproj ^ 2 * Fnorm ^ 2 :=
      mul_le_mul_of_nonneg_right hPsq_le hFsq_nn
    exact mul_le_mul_of_nonneg_right h1 hwsq_nn
  linarith

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem fderiv_tensorTrivProj_pullback_apply_norm_sq_two_term_split
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (X : Π b' : M, TangentSpace I b')
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) (w : E)
    (hXb : X b = trivFromE (I := I) α b w) :
    ‖fderiv ℝ
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α ∘ (extChartAt I α).symm)
        (extChartAt I α b) w‖ ^ 2 ≤
      2 * ‖(trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            (chartTensorRSCovariantDerivative (I := I) r s g α
              (fun b' => S.toSection b') X b)‖ ^ 2 +
        2 * ‖(trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              (- (∑ k : Fin r,
                  chartTensorRSInputSlotCorrection (I := I) r s g α
                    (fun b' => S.toSection b') X b k)
                + (∑ l : Fin s,
                    chartTensorRSOutputSlotCorrection (I := I) r s g α
                      (fun b' => S.toSection b') X b l))‖ ^ 2 := by
  classical
  have hdec := fderiv_tensorTrivProj_pullback_apply_eq_chart_pushforward_cov
    (I := I) (M := M) g r s α S X hb w hXb
  rw [hdec]
  set A : TensorRSSpace r s I b :=
    chartTensorRSCovariantDerivative (I := I) r s g α
      (fun b' => S.toSection b') X b with hA_def
  set B : TensorRSSpace r s I b :=
    - (∑ k : Fin r,
        chartTensorRSInputSlotCorrection (I := I) r s g α
          (fun b' => S.toSection b') X b k)
      + (∑ l : Fin s,
          chartTensorRSOutputSlotCorrection (I := I) r s g α
            (fun b' => S.toSection b') X b l) with hB_def
  have h_split : A - (∑ k : Fin r,
        chartTensorRSInputSlotCorrection (I := I) r s g α
          (fun b' => S.toSection b') X b k)
      + (∑ l : Fin s,
          chartTensorRSOutputSlotCorrection (I := I) r s g α
            (fun b' => S.toSection b') X b l) = A + B := by
    rw [hB_def]
    abel
  rw [h_split]
  rw [((trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b).map_add]
  exact DifferentialGeometry.Analysis.norm_sq_add_le _ _

private lemma sq_apply_le_two_term_of_norm_sq_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : V →L[ℝ] ℝ) (v : V) (a b : ℝ)
    (h : ‖v‖ ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2) :
    (P v) ^ 2 ≤ 2 * ‖P‖ ^ 2 * a ^ 2 + 2 * ‖P‖ ^ 2 * b ^ 2 := by
  have hs : ‖P v‖ ^ 2 ≤ ‖P‖ ^ 2 * ‖v‖ ^ 2 := by
    have hnorm := mul_self_le_mul_self (norm_nonneg (P v)) (P.le_opNorm v)
    simpa only [← sq, mul_pow] using hnorm
  have ht : ‖P v‖ ^ 2 ≤ ‖P‖ ^ 2 * (2 * a ^ 2 + 2 * b ^ 2) :=
    hs.trans (mul_le_mul_of_nonneg_left h (sq_nonneg ‖P‖))
  calc
    (P v) ^ 2 = ‖P v‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ ≤ ‖P‖ ^ 2 * (2 * a ^ 2 + 2 * b ^ 2) := ht
    _ = 2 * ‖P‖ ^ 2 * a ^ 2 + 2 * ‖P‖ ^ 2 * b ^ 2 := by ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem fderiv_tensorChartComponentRaw_pullback_norm_sq_two_term_split
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (X : Π b' : M, TangentSpace I b')
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) (w : E)
    (hXb : X b = trivFromE (I := I) α b w) :
    (fderiv ℝ
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx ∘
          (extChartAt I α).symm)
        (extChartAt I α b) w) ^ 2 ≤
      2 * ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx‖ ^ 2 *
          ‖(trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            (chartTensorRSCovariantDerivative (I := I) r s g α
              (fun b' => S.toSection b') X b)‖ ^ 2 +
        2 * ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx‖ ^ 2 *
          ‖(trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            (- (∑ k : Fin r,
                chartTensorRSInputSlotCorrection (I := I) r s g α
                  (fun b' => S.toSection b') X b k)
              + (∑ l : Fin s,
                  chartTensorRSOutputSlotCorrection (I := I) r s g α
                    (fun b' => S.toSection b') X b l))‖ ^ 2 := by
  classical
  have hb_chart : b ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hb
  have hb_int : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hb
  have hchain := ChartTensor.Components.tensorChartComponentRaw_partial_decomp
    (I := I) (M := M) g r s α S hb_chart hb_int Idx Jdx w
  have hsplit := fderiv_tensorTrivProj_pullback_apply_norm_sq_two_term_split
    (I := I) (M := M) g r s α S X hb w hXb
  rw [hchain]
  exact sq_apply_le_two_term_of_norm_sq_le
    (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx)
    (fderiv ℝ
      (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α ∘ (extChartAt I α).symm)
      (extChartAt I α b) w)
    _ _ hsplit

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem exists_const_fderiv_tensorChartComponentRaw_pullback_norm_sq_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E))
        {b : M} (_hb : b ∈ chartLeviCivitaGoodSet (I := I) α) (w : E),
        (fderiv ℝ
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx ∘
              (extChartAt I α).symm)
            (extChartAt I α b) w) ^ 2 ≤
          C * ‖fderiv ℝ
              (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α ∘ (extChartAt I α).symm)
              (extChartAt I α b)‖ ^ 2 * ‖w‖ ^ 2 := by
  classical
  refine ⟨(chartComponentProjectionUniformBound (E := E) r s) ^ 2,
    sq_nonneg _, ?_⟩
  intro S Idx Jdx b hb w
  exact fderiv_tensorChartComponentRaw_pullback_norm_sq_le_uniform
    (I := I) (M := M) g r s α S Idx Jdx hb w




end DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent

end
