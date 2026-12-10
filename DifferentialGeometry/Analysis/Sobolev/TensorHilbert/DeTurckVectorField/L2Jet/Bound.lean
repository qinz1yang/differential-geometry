module

public import Mathlib.Analysis.MeanInequalities
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField.L2JetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.L2Jet.DiagonalProductGridIntegral
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.L2Jet.RaisedKoszulNorm
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.LoweredRepresentation

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath (metricPerturbationPath)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem cometricCastG0_sup_and_jetL2_bound
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x
            ((cometricDoubleTraceCast (I := I) g₀ g₁).toSection x) ≤ Λ ^ 2) ∧
        ∀ (i : ℕ), i ≤ a + 1 →
          ∑ l ∈ Finset.range (i + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l (cometricDoubleTraceCast (I := I) g₀ g₁)‖ ^ 2 ≤ F
                i := by
  classical
  set Φ : SmoothCcTensor g₀ 3 1 := cometricDoubleTraceField (I := I) g₀ 1 with hΦ_def
  obtain ⟨C_base, hC_base_nn, hC_base⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨K_mos, hK_mos_nn, hK_mos⟩ :=
    diagonalProductGrid_riemannianFiberNormSq_integral_ballUniform_succ
      (I := I) (M := M) g₀ a ha_super hR
  have hSΦ_ex : ∀ i : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i Φ).toSection x) ≤ K :=
    fun i => Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 3 (1 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i Φ)
  choose SΦ hSΦ_nn hSΦ using hSΦ_ex
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  set KW : ℕ → ℝ := fun q => fr ^ 2 * C_base q * K_mos q with hKW_def
  set FW : ℕ → ℝ := fun i => ∑ q ∈ Finset.range (i + 1), KW q with hFW_def
  set KD : ℕ → ℝ := fun l => diagonalGridGrowthFactor (E := E) l *
    (∑ i' ∈ Finset.range (l + 1), SΦ i') * FW l with hKD_def
  set aL : ℕ → ℝ :=
    fun l => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l Φ‖ ^ 2 with haL_def
  set Ff : ℕ → ℝ :=
    fun i => ∑ l ∈ Finset.range (i + 1), (2 * aL l + 2 * KD l) with hFf_def
  set ΛT2 : ℝ := fr ^ 2 * C_base 0 with hΛT2_def
  have hFnn : ∀ i, 0 ≤ Ff i := by
    intro i
    simp only [hFf_def]
    apply Finset.sum_nonneg
    intro l _
    have h1 : 0 ≤ aL l := by simp only [haL_def]; positivity
    have h2 : 0 ≤ KD l := by
      simp only [hKD_def, hFW_def, hKW_def]
      refine mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg _)
        (Finset.sum_nonneg (fun i' _ => hSΦ_nn i'))) ?_
      exact Finset.sum_nonneg (fun q _ =>
        mul_nonneg (mul_nonneg (by positivity) (hC_base_nn q)) (hK_mos_nn q))
    linarith
  refine ⟨Real.sqrt (2 * SΦ 0 + 2 * (SΦ 0 * ΛT2)), Ff, Real.sqrt_nonneg _, hFnn, ?_⟩
  · intro g₁ P δ hδ_le hδ htie hPball
    by_cases hMne : Nonempty M
    · obtain ⟨x₀⟩ := hMne
      have hδ0 : 0 ≤ δ := by
        obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
          have : Nontrivial (TangentSpace I x₀) := by
            have hfr' : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
              have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
              rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
            exact Module.nontrivial_of_finrank_pos hfr'
          exact exists_ne 0
        have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
        have hbound := hδ x₀ v v
        have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
        have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
        by_contra hδc
        have hδc' : δ < 0 := lt_of_not_ge hδc
        have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
          have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
          exact mul_neg_of_neg_of_pos h1 hsqrt_pos
        linarith [le_trans habs_nn hbound]
      set W : SmoothCcTensor g₀ 3 3 :=
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 2 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
        with hW_def
      have hid : cometricDoubleTraceCast (I := I) g₀ g₁ =
          Φ + OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W := by
        have h := cometricDoubleTraceCast_eq_add_operatorFieldComp (I := I) g₀ g₁
        rw [← hΦ_def, ← hW_def] at h
        exact h
      have hΛT : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 3 x (W.toSection x) ≤ ΛT2 := by
        intro x
        have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 2
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) 0 x
        simp only [CovariantGradient.iteratedCovGrad_zero] at h1
        rw [← hW_def, ← hfr_def] at h1
        have h2 := hC_base g₁ P htie hδ_le hδ0 hδ 0 x
        simp only [CovariantGradient.iteratedCovGrad_zero] at h2
        have hgrid0 : (∑ n ∈ Finset.range (0 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 0,
            ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) = 1 := by
          simp
        rw [hgrid0, mul_one] at h2
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 3 x (W.toSection x)
            ≤ fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
                ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) := h1
          _ ≤ fr ^ 2 * C_base 0 := mul_le_mul_of_nonneg_left h2 (sq_nonneg fr)
          _ = ΛT2 := hΛT2_def.symm
      have hstep2 : ∀ q : ℕ, q ≤ a + 1 →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 q W‖ ^ 2 ≤ KW q := by
        intro q hq
        obtain ⟨hgi, hgb⟩ := hK_mos P hPball q hq
        have hpt : ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + q) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 q W).toSection x) ≤
              fr ^ 2 * C_base q *
                (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                  ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
          intro x
          have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 2
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) q x
          rw [← hW_def, ← hfr_def] at h1
          have h2 := hC_base g₁ P htie hδ_le hδ0 hδ q x
          calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + q) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 q W).toSection x)
              ≤ fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + q) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q
                    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) := h1
            _ ≤ fr ^ 2 * (C_base q *
                  (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                    ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))) :=
                mul_le_mul_of_nonneg_left h2 (sq_nonneg fr)
            _ = fr ^ 2 * C_base q *
                  (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                    ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by ring
        have hint : MeasureTheory.Integrable
            (fun x => fr ^ 2 * C_base q *
              (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) := hgi.const_mul _
        have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3
          (3 + q)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 q W) _ hint hpt
        refine le_trans hkey ?_
        rw [MeasureTheory.integral_const_mul, hKW_def]
        exact mul_le_mul_of_nonneg_left hgb (mul_nonneg (sq_nonneg fr) (hC_base_nn q))
      have hstep3 : ∀ l : ℕ, l ≤ a + 1 →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W)‖ ^
            2 ≤
            KD l := by
        intro l hl
        have hpt : ∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l
                  (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W)).toSection x) ≤
              (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
                (∑ q ∈ Finset.range (l + 1),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + q) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 q W).toSection x)) := by
          intro x
          refine le_trans
            (DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
            (I := I) (M := M) g₀ l 3 3 1 Φ W x) ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg _)
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun i' _ => ?_)
          refine mul_le_mul (hSΦ i' x) ?_
            (Finset.sum_nonneg (fun q _ => riemannianFiberNormSq_nonneg _ _ _ _ _)) (hSΦ_nn i')
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun q _ _ => riemannianFiberNormSq_nonneg _ _ _ _ _)
          intro q hq
          rw [Finset.mem_range] at hq ⊢
          omega
        have hint : MeasureTheory.Integrable
            (fun x => (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              (∑ q ∈ Finset.range (l + 1),
                riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + q) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 q W).toSection x)))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
          apply MeasureTheory.Integrable.const_mul
          apply MeasureTheory.integrable_finsetSum
          intro q _
          exact Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 3 (3 + q)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 q W)
        have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3
          (1 + l)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W)) _
            hint hpt
        refine le_trans hkey ?_
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_finsetSum _ (fun q _ =>
            Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 3 (3 + q)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 q W))]
        have hconv : ∀ q ∈ Finset.range (l + 1),
            (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + q) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 q W).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 q W‖ ^ 2 := by
          intro q _
          rw [SmoothCcTensor.norm_def,
            Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 3
              (3 + q)
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 q W)]
        rw [Finset.sum_congr rfl hconv]
        simp only [hKD_def]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (operatorFieldApplicationGdiag_nonneg _) (Finset.sum_nonneg (fun i' _ => hSΦ_nn i')))
        simp only [hFW_def]
        exact Finset.sum_le_sum (fun q hq => hstep2 q (by rw [Finset.mem_range] at hq; omega))
      refine ⟨?_, ?_⟩
      · intro x
        have hΛT2_nn : 0 ≤ ΛT2 := by rw [hΛT2_def]; exact mul_nonneg (sq_nonneg fr) (hC_base_nn 0)
        rw [Real.sq_sqrt (by
          have := hSΦ_nn 0
          have := mul_nonneg (hSΦ_nn 0) hΛT2_nn
          linarith : (0 : ℝ) ≤ 2 * SΦ 0 + 2 * (SΦ 0 * ΛT2))]
        rw [hid, SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
        refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 1 x
          (Φ.toSection x) ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W).toSection x)) ?_
        have hΦ0 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x (Φ.toSection x) ≤ SΦ 0 := by
          have h := hSΦ 0 x
          simp only [CovariantGradient.iteratedCovGrad_zero] at h
          exact h
        have hDIFF0 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x
            ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W).toSection x) ≤ SΦ 0 * ΛT2 := by
          refine le_trans (OperatorField.riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 3 3 1 x
            (Φ.toSection x) (W.toSection x)) ?_
          exact mul_le_mul hΦ0 (hΛT x) (riemannianFiberNormSq_nonneg _ _ _ _ _) (hSΦ_nn 0)
        linarith
      · intro i hi
        simp only [hFf_def]
        refine Finset.sum_le_sum (fun l hl => ?_)
        have hl_a : l ≤ a + 1 := by rw [Finset.mem_range] at hl; omega
        rw [hid, iteratedCovGrad_add]
        have hKDl := hstep3 l hl_a
        have haLl : aL l = ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l Φ‖ ^ 2 := by simp only [haL_def]
        have hsq := pow_le_pow_left₀ (norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l Φ +
            CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W)))
          (norm_add_le (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l Φ)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W))) 2
        nlinarith only [hsq, hKDl, haLl,
          sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l Φ‖ -
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W)‖)]
    · have hem : IsEmpty M := not_nonempty_iff.mp hMne
      refine ⟨fun x => (hem.false x).elim, ?_⟩
      intro i hi
      have hz : ∀ l : ℕ,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l (cometricDoubleTraceCast (I := I) g₀ g₁)‖ = 0 := by
        intro l
        rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
          MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
      have hsum0 : (∑ l ∈ Finset.range (i + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 l (cometricDoubleTraceCast (I := I) g₀ g₁)‖ ^ 2) =
            0 := by
        apply Finset.sum_eq_zero
        intro l _
        rw [hz l]; ring
      rw [hsum0]
      exact hFnn i

omit [BoundarylessManifold I M] in
private theorem exists_window_pointwise_jet_le (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Λw : ℝ, 0 ≤ Λw ∧
      ∀ (P : SmoothCcTensor g₀ 0 2),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ j : ℕ, j ≤ 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x) ≤ Λw ^ 2 := by
  obtain ⟨Cemb, hCemb_nn, hCemb⟩ :=
    DifferentialGeometry.Analysis.Spectral.deTurckSmoothRemainderDiff_supercritical_pointwise_jet_le_fixedWindow
      (I := I) (M := M) g₀ a ha_super
  refine ⟨Cemb * Real.sqrt ((a + 1 + 1 : ℕ) : ℝ) * R, by positivity, ?_⟩
  intro P hPball j hj x
  have hsum_le : ∑ i ∈ Finset.range (a + 1 + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2 ≤ ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := by
    calc ∑ i ∈ Finset.range (a + 1 + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2
        ≤ ∑ _i ∈ Finset.range (a + 1 + 1), R ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have hile : i ≤ a + 2 := by have := Finset.mem_range.mp hi; omega
          nlinarith only [norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P), hPball i hile, hR]
      _ = ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hwin := hCemb P x
  have hjmem : j ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
  have hsingle : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x) ≤
      ∑ m ∈ Finset.range 3, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x) :=
    Finset.single_le_sum
      (f := fun m => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x))
      (fun m _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + m) x _) hjmem
  have hLam2 : (Cemb * Real.sqrt ((a + 1 + 1 : ℕ) : ℝ) * R) ^ 2 =
      Cemb ^ 2 * ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [hLam2]
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)
      ≤ ∑ m ∈ Finset.range 3, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x) := hsingle
    _ ≤ Cemb ^ 2 * ∑ i ∈ Finset.range (a + 1 + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2 := hwin
    _ ≤ Cemb ^ 2 * (((a + 1 + 1 : ℕ) : ℝ) * R ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = Cemb ^ 2 * ((a + 1 + 1 : ℕ) : ℝ) * R ^ 2 := by ring

private theorem raisedKoszul_riemannianFiberNormSq_lowOrder_le (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ n : ℕ, n ≤ 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)).toSection x) ≤
          Λ := by
  obtain ⟨Λw, hΛw_nn, hΛw⟩ :=
    exists_window_pointwise_jet_le (I := I) (M := M) g₀ a ha_super hR
  refine ⟨10 * Λw ^ 2, by positivity, ?_⟩
  intro g₁ P htie hPball n hn x
  have hTjet : ∀ j : ℕ, j ≤ 1 + 1 → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection y) ≤ Λw ^ 2 :=
    fun j hj y => hΛw P hPball j (by omega) y
  have hkos := RaisedKoszul.riemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le (I := I) (M := M) g₀ 1 P hTjet n hn x
  have heqr : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ P)).toSection x) := by
    rw [RaisedKoszul.raisedKoszul_eq_cometricRaiseSlot0Field_koszulCovecCc (I := I) g₀ g₁ P htie]
    exact RaisedKoszul.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_koszul_eq (I := I) g₀ P n x
  rw [heqr]
  exact hkos

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma window_grid_le (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (n : ℕ) {Λw : ℝ}
    (hwin : ∀ j : ℕ, j ≤ n → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x) ≤ Λw ^ 2)
    (x : M) :
    (∑ m ∈ Finset.range (n + 1),
      ∑ e ∈ Finset.Nat.antidiagonalTuple m n,
        ∏ k : Fin m,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e k) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e k) P).toSection x)) ≤
      (∑ m ∈ Finset.range (n + 1),
        ((Finset.Nat.antidiagonalTuple m n).card : ℝ)) * max (Λw ^ 2) 1 ^ n := by
  have hmax1 : (1 : ℝ) ≤ max (Λw ^ 2) 1 := le_max_right _ _
  have hmax_nn : (0 : ℝ) ≤ max (Λw ^ 2) 1 := le_trans zero_le_one hmax1
  have hterm : ∀ m ∈ Finset.range (n + 1), ∀ e ∈ Finset.Nat.antidiagonalTuple m n,
      (∏ k : Fin m,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e k) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e k) P).toSection x)) ≤
        max (Λw ^ 2) 1 ^ n := by
    intro m hm e he
    have hsum_e : ∑ k, e k = n := Finset.Nat.mem_antidiagonalTuple.mp he
    have hek_le : ∀ k : Fin m, e k ≤ n := by
      intro k
      rw [← hsum_e]
      exact Finset.single_le_sum (fun k' _ => Nat.zero_le _) (Finset.mem_univ k)
    have hprod1 : (∏ k : Fin m,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e k) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e k) P).toSection x)) ≤
        ∏ _k : Fin m, max (Λw ^ 2) 1 := by
      apply Finset.prod_le_prod₀
      · intro k _
        exact riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + e k) x _
      · intro k _
        exact le_trans (hwin (e k) (hek_le k) x) (le_max_left _ _)
    have hm_le : m ≤ n := by have := Finset.mem_range.mp hm; omega
    calc (∏ k : Fin m,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e k) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e k) P).toSection x))
        ≤ ∏ _k : Fin m, max (Λw ^ 2) 1 := hprod1
      _ = max (Λw ^ 2) 1 ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ max (Λw ^ 2) 1 ^ n := pow_le_pow_right₀ hmax1 hm_le
  calc (∑ m ∈ Finset.range (n + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple m n,
          ∏ k : Fin m,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e k) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e k) P).toSection x))
      ≤ ∑ m ∈ Finset.range (n + 1),
          ∑ _e ∈ Finset.Nat.antidiagonalTuple m n, max (Λw ^ 2) 1 ^ n := by
        apply Finset.sum_le_sum
        intro m hm
        apply Finset.sum_le_sum
        intro e he
        exact hterm m hm e he
    _ = (∑ m ∈ Finset.range (n + 1),
          ((Finset.Nat.antidiagonalTuple m n).card : ℝ)) * max (Λw ^ 2) 1 ^ n := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_const, nsmul_eq_mul]

private theorem sharpFlatEndoCc_lowOrder_jetL2_succ
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ F : ℕ → ℝ), (∀ n, 0 ≤ Λ n) ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ n : ℕ, n ≤ 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n
              (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤ Λ n) ∧
        (∀ i : ℕ, i ≤ a + 1 →
          ∑ q ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨C_base, hC_base_nn, hC_base⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨K_mos, hK_mos_nn, hK_mos⟩ :=
    diagonalProductGrid_riemannianFiberNormSq_integral_ballUniform_succ (I := I) (M := M) g₀ a
      ha_super hR
  obtain ⟨Λw, hΛw_nn, hΛw⟩ :=
    exists_window_pointwise_jet_le (I := I) (M := M) g₀ a ha_super hR
  set IdIns : SmoothCcTensor g₀ 1 1 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) with hIdIns_def
  have hSId_ex : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n IdIns).toSection x) ≤ K :=
    fun n => Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 1 (1 + n)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n IdIns)
  choose SId hSId_nn hSId using hSId_ex
  set Gw : ℕ → ℝ := fun n => (∑ m ∈ Finset.range (n + 1),
    ((Finset.Nat.antidiagonalTuple m n).card : ℝ)) * max (Λw ^ 2) 1 ^ n with hGw_def
  have hGw_nn : ∀ n, 0 ≤ Gw n := by
    intro n
    rw [hGw_def]
    apply mul_nonneg (Finset.sum_nonneg (fun m _ => Nat.cast_nonneg _))
    apply pow_nonneg
    exact le_trans zero_le_one (le_max_right _ _)
  set FId : ℕ → ℝ := fun q => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2 with hFId_def
  have hFId_nn : ∀ q, 0 ≤ FId q := fun q => sq_nonneg _
  refine ⟨fun n => 2 * (C_base n * Gw n) + 2 * SId n,
    fun i => ∑ q ∈ Finset.range (i + 1), (2 * (C_base q * K_mos q) + 2 * FId q),
    fun n => add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (hC_base_nn n) (hGw_nn n)))
      (mul_nonneg (by norm_num) (hSId_nn n)),
    fun i => Finset.sum_nonneg (fun q _ => add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (hC_base_nn q) (hK_mos_nn q)))
      (mul_nonneg (by norm_num) (hFId_nn q))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  set DiffIns : SmoothCcTensor g₀ 1 1 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) with hDiffIns_def
  have hdecomp : sharpFlatEndoCc (I := I) g₀ g₁ = DiffIns + IdIns := by
    rw [DifferentialGeometry.Analysis.Spectral.sharpFlatEndoCc_eq_endoSlotZeroCcTensor (I := I) (M := M) g₀ g₁,
      Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.metricComparisonEndomorphismField_diff_split (I := I) (M := M) g₀ g₁,
      slotInsertEndoCc_add_local (I := I) (M := M) g₀ 0]
  have hDiff_pt : ∀ n : ℕ, ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n DiffIns).toSection x) ≤
      C_base n * ∑ m ∈ Finset.range (n + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple m n,
          ∏ k : Fin m,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e k) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e k) P).toSection x) :=
    fun n x => hC_base g₁ P htie hδ_le hδ0 hδ n x
  refine ⟨?_, ?_⟩
  · intro n hn x
    have hsplit : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n DiffIns).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n IdIns).toSection x) := by
      rw [hdecomp, iteratedCovGrad_add]
      rw [show ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n DiffIns +
            CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n IdIns).toSection x) =
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n DiffIns).toSection x +
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n IdIns).toSection x from by
        rw [SmoothCcTensor.toSection_add]; rfl]
      exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (1 + n) x _ _
    have hwin_n : ∀ j : ℕ, j ≤ n → ∀ y : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection y) ≤ Λw ^ 2 :=
      fun j hj y => hΛw P hPball j (by omega) y
    have hgrid := window_grid_le (I := I) (M := M) g₀ P n hwin_n x
    have hDn : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 n DiffIns).toSection x) ≤ C_base n * Gw n :=
      le_trans (hDiff_pt n x) (by
        rw [hGw_def]
        exact mul_le_mul_of_nonneg_left hgrid (hC_base_nn n))
    have hIn := hSId n x
    linarith [hsplit, hDn, hIn]
  · intro i hi
    have hterm : ∀ q ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2 ≤
          2 * (C_base q * K_mos q) + 2 * FId q := by
      intro q hq
      have hq_le : q ≤ a + 1 := by have := Finset.mem_range.mp hq; omega
      obtain ⟨hgi, hgb⟩ := hK_mos P hPball q hq_le
      have hDq : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ ^ 2 ≤ C_base q * K_mos q := by
        have hint : MeasureTheory.Integrable
            (fun x => C_base q *
              (∑ m ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple m q,
                ∏ k : Fin m, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e k) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e k) P).toSection x)))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) := hgi.const_mul _
        have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
          1 (1 + q) (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns) _ hint (fun x => hDiff_pt q x)
        refine le_trans hkey ?_
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hgb (hC_base_nn q)
      have htri : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)‖ ≤
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ +
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ := by
        rw [hdecomp, iteratedCovGrad_add]
        exact norm_add_le _ _
      have hFIdq : FId q = ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖ ^ 2 := rfl
      nlinarith only [htri, hDq, hFIdq.ge,
        norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns),
        norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns),
        norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q (sharpFlatEndoCc (I := I) g₀ g₁)),
        sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q DiffIns‖ -
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q IdIns‖)]
    exact Finset.sum_le_sum hterm

private theorem connectionDifferenceSection_lowOrder_jetL2_succ
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ F : ℕ → ℝ), (∀ n, 0 ≤ Λ n) ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ n : ℕ, n ≤ 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
              (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤ Λ n) ∧
        (∀ i : ℕ, i ≤ a + 1 →
          ∑ q ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 q (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨ΛK, FK, hΛK_nn, hFK_nn, hK⟩ :=
    raisedKoszul_order0sup_jetL2_succ (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨ΛKlow, hΛKlow_nn, hKlow⟩ :=
    raisedKoszul_riemannianFiberNormSq_lowOrder_le (I := I) (M := M) g₀ a ha_super hR
  obtain ⟨ΛS, FS, hΛS_nn, hFS_nn, hS⟩ :=
    sharpFlatEndoCc_lowOrder_jetL2_succ (I := I) (M := M) g₀ a ha_super hR hδ₀
  have hTA_ex : ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g₀ 1 2) (T : SmoothCcTensor g₀ 1 1)
        (ΛS' ΛT' : ℝ), 0 ≤ ΛS' → 0 ≤ ΛT' →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (S.toSection x) ≤ ΛS' ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (T.toSection x) ≤ ΛT' ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ i ∈ Finset.range (q + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i S).toSection x)
                * ∑ l ∈ Finset.range (q + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ i ∈ Finset.range (q + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i S).toSection x)
                * ∑ l ∈ Finset.range (q + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            C * (ΛT' ^ 2 * ∑ i ∈ Finset.range (q + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i S‖ ^ 2
                + ΛS' ^ 2 * ∑ l ∈ Finset.range (q + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T‖ ^ 2) := by
    intro q
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 1 1 2 1 q
    exact ⟨C, hC_nn, fun S T ΛS' ΛT' h1 h2 h3 h4 => hC S T ΛS' ΛT' h1 h2 h3 h4⟩
  choose CT hCT_nn hCT using hTA_ex
  refine ⟨fun n => diagonalGridGrowthFactor (E := E) n *
      ((∑ i ∈ Finset.range (n + 1), ΛKlow) * (∑ l ∈ Finset.range (n + 1), ΛS l)),
    fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (CT q * (ΛS 0 * FK q + ΛK ^ 2 * FS q)),
    fun n => by
      apply mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) n)
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => hΛKlow_nn)
        (Finset.sum_nonneg fun l _ => hΛS_nn l),
    fun i => Finset.sum_nonneg fun q _ => by
      apply mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) q)
      apply mul_nonneg (hCT_nn q)
      exact add_nonneg (mul_nonneg (hΛS_nn 0) (hFK_nn q))
        (mul_nonneg (sq_nonneg _) (hFS_nn q)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hKsup, hKsum⟩ := hK g₁ P hδ_le hδ htie hPball
  obtain ⟨hSlow, hSsum⟩ := hS g₁ P htie hδ_le hδ0 hδ hPball
  have hid : ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀ =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 (raisedKoszul (I := I) g₀ g₁)
        (sharpFlatEndoCc (I := I) g₀ g₁) :=
    connectionDifferenceSection_eq_operatorFieldComposition_raisedKoszul_sharpFlatEndoCc (I := I) (M := M) g₀ g₁
  refine ⟨?_, ?_⟩
  · intro n hn x
    rw [hid]
    refine le_trans
      (DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ n 1 1 2 (raisedKoszul (I := I) g₀ g₁)
      (sharpFlatEndoCc (I := I) g₀ g₁) x) ?_
    refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) n)
    have hKn : ∀ i' ∈ Finset.range (n + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i' (raisedKoszul (I := I) g₀ g₁)).toSection x)
          * ∑ l ∈ Finset.range (n + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
                  (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
        ΛKlow * ∑ l ∈ Finset.range (n + 1), ΛS l := by
      intro i' hi'
      have hi'n : i' ≤ n := by have := Finset.mem_range.mp hi'; omega
      have hKfac := hKlow g₁ P htie hPball i' (by omega) x
      have hSfac : (∑ l ∈ Finset.range (n + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
              (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x)) ≤
          ∑ l ∈ Finset.range (n + 1), ΛS l := by
        calc (∑ l ∈ Finset.range (n + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
                  (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x))
            ≤ ∑ l ∈ Finset.range (n + 1 - i'), ΛS l :=
              Finset.sum_le_sum (fun l hl => hSlow l (by
                have := Finset.mem_range.mp hl; omega) x)
          _ ≤ ∑ l ∈ Finset.range (n + 1), ΛS l :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun z hz => Finset.mem_range.mpr
                  (lt_of_lt_of_le (Finset.mem_range.mp hz) (Nat.sub_le (n + 1) i')))
                (fun l _ _ => hΛS_nn l)
      exact mul_le_mul hKfac hSfac
        (Finset.sum_nonneg fun l _ => riemannianFiberNormSq_nonneg _ _ _ _ _)
        hΛKlow_nn
    refine le_trans (Finset.sum_le_sum hKn) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  · intro i hi
    have hterm : ∀ q ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 q (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 ≤
          diagonalGridGrowthFactor (E := E) q * (CT q * (ΛS 0 * FK q + ΛK ^ 2 * FS q)) := by
      intro q hq
      have hq_le : q ≤ a + 1 := by have := Finset.mem_range.mp hq; omega
      have hS0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
          ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) ≤ (Real.sqrt (ΛS 0)) ^ 2 := by
        intro x
        rw [Real.sq_sqrt (hΛS_nn 0)]
        have h := hSlow 0 (by omega) x
        simpa only [CovariantGradient.iteratedCovGrad_zero] using h
      have hKs : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((raisedKoszul (I := I) g₀ g₁).toSection x) ≤ ΛK ^ 2 := hKsup
      obtain ⟨hgrid_int, hgrid_bound⟩ := hCT q (raisedKoszul (I := I) g₀ g₁)
        (sharpFlatEndoCc (I := I) g₀ g₁) ΛK (Real.sqrt (ΛS 0)) hΛK_nn
        (Real.sqrt_nonneg _) hKs hS0
      rw [hid]
      have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
        1 (2 + q)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 q
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 (raisedKoszul (I := I) g₀ g₁)
            (sharpFlatEndoCc (I := I) g₀ g₁)))
        (fun x => diagonalGridGrowthFactor (E := E) q *
          ∑ n ∈ Finset.range (q + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)).toSection x)
              * ∑ l ∈ Finset.range (q + 1 - n),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
                      (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x))
        (hgrid_int.const_mul (diagonalGridGrowthFactor (E := E) q))
        (fun x =>
          DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
          (I := I) (M := M) g₀ q 1 1 2 (raisedKoszul (I := I) g₀ g₁)
          (sharpFlatEndoCc (I := I) g₀ g₁) x)
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) q)
      refine le_trans hgrid_bound ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCT_nn q)
      have h1 : (Real.sqrt (ΛS 0)) ^ 2 = ΛS 0 := Real.sq_sqrt (hΛS_nn 0)
      rw [h1]
      have hKsq := hKsum q hq_le
      have hSsq := hSsum q hq_le
      have e1 : ΛS 0 * (∑ n ∈ Finset.range (q + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)‖ ^ 2) ≤
          ΛS 0 * FK q := mul_le_mul_of_nonneg_left hKsq (hΛS_nn 0)
      have e2 : ΛK ^ 2 * (∑ l ∈ Finset.range (q + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l (sharpFlatEndoCc (I := I) g₀ g₁)‖ ^ 2) ≤
          ΛK ^ 2 * FS q := mul_le_mul_of_nonneg_left hSsq (sq_nonneg ΛK)
      linarith [e1, e2]
    exact Finset.sum_le_sum hterm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma norm_iteratedCovGrad_connectionDifferenceLoweredCc_eq_connectionDifferenceSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (n : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ := by
  refine DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ n x

private theorem connectionDifferenceLoweredVariation_lowOrder_jetL2_succ
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ F : ℕ → ℝ), (∀ n, 0 ≤ Λ n) ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ n : ℕ, n ≤ 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n
              (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤ Λ n) ∧
        (∀ i : ℕ, i ≤ a + 1 →
          ∑ q ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)‖
              ^ 2 ≤
              F i) := by
  classical
  obtain ⟨ΛC, FC, hΛC_nn, hFC_nn, hC⟩ :=
    connectionDifferenceSection_lowOrder_jetL2_succ (I := I) (M := M) g₀ a ha_super hR hδ₀
  have hSBackground_ex : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x) ≤
        K :=
    fun n => Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 0 (3 + n)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))
  choose SBackground hSBackground_nn hSBackground using hSBackground_ex
  set FBackground : ℕ → ℝ :=
    fun q => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)‖ ^ 2
    with hFBackground_def
  have hFBackground_nn : ∀ q, 0 ≤ FBackground q := fun q => sq_nonneg _
  refine ⟨fun n => 2 * ΛC n + 2 * SBackground n,
    fun i => ∑ q ∈ Finset.range (i + 1), (2 * FC i + 2 * FBackground q),
    fun n => add_nonneg (mul_nonneg (by norm_num) (hΛC_nn n))
      (mul_nonneg (by norm_num) (hSBackground_nn n)),
    fun i => Finset.sum_nonneg (fun q _ => add_nonneg
      (mul_nonneg (by norm_num) (hFC_nn i)) (mul_nonneg (by norm_num) (hFBackground_nn q))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hClow, hCsum⟩ := hC g₁ P htie hδ_le hδ0 hδ hPball
  refine ⟨?_, ?_⟩
  · intro n hn x
    have hsplit : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n
          (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)
          + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x) := by
      rw [Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff, iteratedCovGrad_sub]
      rw [show ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) -
            CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x) =
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x +
            -((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x) from by
        rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
          sub_eq_add_neg]]
      refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (3 + n) x _ _) ?_
      rw [riemannianFiberNormSq_neg_fib]
    have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x) ≤
        ΛC n := by
      rw [metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ n x]
      exact hClow n hn x
    linarith [hsplit, h1, hSBackground n x]
  · intro i hi
    have hterm : ∀ q ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2
          ≤
          2 * FC i + 2 * FBackground q := by
      intro q hq
      have h1 : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤
          FC i := by
        rw [norm_iteratedCovGrad_connectionDifferenceLoweredCc_eq_connectionDifferenceSection (I := I) (M := M) g₀ g₁ q]
        refine le_trans ?_ (hCsum i hi)
        exact Finset.single_le_sum
          (f := fun q' => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 q'
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2)
          (fun q' _ => sq_nonneg _) hq
      have htri : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
        (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)‖ ≤
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ +
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)‖ := by
        rw [Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff, iteratedCovGrad_sub]
        exact norm_sub_le _ _
      have hFBackgroundq : FBackground q =
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)‖ ^ 2 := rfl
      nlinarith only [htri, h1, hFBackgroundq.ge,
        norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)),
        norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)),
        norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
          (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)),
        sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ -
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)‖)]
    exact Finset.sum_le_sum hterm

private theorem cometricCastG0_riemannianFiberNormSq_lowOrder_le (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℕ → ℝ, (∀ n, 0 ≤ Λ n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ n : ℕ, n ≤ 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n
              (cometricDoubleTraceCast (I := I) g₀ g₁)).toSection x) ≤ Λ n := by
  classical
  obtain ⟨C_base, hC_base_nn, hC_base⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Λw, hΛw_nn, hΛw⟩ :=
    exists_window_pointwise_jet_le (I := I) (M := M) g₀ a ha_super hR
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  set Φ : SmoothCcTensor g₀ 3 1 := cometricDoubleTraceField (I := I) g₀ 1 with hΦ_def
  have hSΦ_ex : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n Φ).toSection x) ≤ K :=
    fun n => Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 3 (1 + n)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n Φ)
  choose SΦ hSΦ_nn hSΦ using hSΦ_ex
  set Gw : ℕ → ℝ := fun n => (∑ m ∈ Finset.range (n + 1),
    ((Finset.Nat.antidiagonalTuple m n).card : ℝ)) * max (Λw ^ 2) 1 ^ n with hGw_def
  have hGw_nn : ∀ n, 0 ≤ Gw n := by
    intro n
    rw [hGw_def]
    apply mul_nonneg (Finset.sum_nonneg (fun m _ => Nat.cast_nonneg _))
    apply pow_nonneg
    exact le_trans zero_le_one (le_max_right _ _)
  refine ⟨fun n => 2 * SΦ n + 2 * (diagonalGridGrowthFactor (E := E) n *
      ((∑ i' ∈ Finset.range (n + 1), SΦ i') *
        (∑ l ∈ Finset.range (n + 1), fr ^ 2 * (C_base l * Gw l)))),
    fun n => add_nonneg (mul_nonneg (by norm_num) (hSΦ_nn n))
      (mul_nonneg (by norm_num) (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) n)
        (mul_nonneg (Finset.sum_nonneg fun i' _ => hSΦ_nn i')
          (Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg fr)
            (mul_nonneg (hC_base_nn l) (hGw_nn l)))))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball n hn x
  set W33 : SmoothCcTensor g₀ 3 3 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 2 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
    with hW33_def
  have hwin_n : ∀ j : ℕ, j ≤ n → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) y
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection y) ≤ Λw ^ 2 :=
    fun j hj y => hΛw P hPball j (by omega) y
  have hW33_pt : ∀ l : ℕ, l ≤ n → ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + l) y
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 l W33).toSection y) ≤
      fr ^ 2 * (C_base l * Gw l) := by
    intro l hl y
    have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 2
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) l y
    rw [← hW33_def, ← hfr_def] at h1
    have h2 := hC_base g₁ P htie hδ_le hδ0 hδ l y
    have hwin_l : ∀ j : ℕ, j ≤ l → ∀ z : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) z
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection z) ≤ Λw ^ 2 :=
      fun j hj z => hwin_n j (by omega) z
    have hgrid := window_grid_le (I := I) (M := M) g₀ P l hwin_l y
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + l) y
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 l W33).toSection y)
        ≤ fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) y
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection y) := h1
      _ ≤ fr ^ 2 * (C_base l *
            (∑ m ∈ Finset.range (l + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple m l,
              ∏ k : Fin m, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e k) y
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e k) P).toSection y))) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg fr)
      _ ≤ fr ^ 2 * (C_base l * Gw l) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg fr)
          rw [hGw_def]
          exact mul_le_mul_of_nonneg_left hgrid (hC_base_nn l)
  have hid : cometricDoubleTraceCast (I := I) g₀ g₁ =
      Φ + OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W33 := by
    have h := cometricDoubleTraceCast_eq_add_operatorFieldComp (I := I) g₀ g₁
    rw [← hΦ_def, ← hW33_def] at h
    exact h
  have hsplit : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + n) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n (cometricDoubleTraceCast (I := I) g₀ g₁)).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n Φ).toSection x)
        + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W33)).toSection x) := by
    rw [hid, iteratedCovGrad_add]
    rw [show ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n Φ +
          CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W33)).toSection x) =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n Φ).toSection x +
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W33)).toSection x from by
      rw [SmoothCcTensor.toSection_add]; rfl]
    exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 (1 + n) x _ _
  have happ : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + n) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 3 1 Φ W33)).toSection x) ≤
      diagonalGridGrowthFactor (E := E) n *
        ((∑ i' ∈ Finset.range (n + 1), SΦ i') *
          (∑ l ∈ Finset.range (n + 1), fr ^ 2 * (C_base l * Gw l))) := by
    refine le_trans
      (DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ n 3 3 1 Φ W33 x) ?_
    refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) n)
    have hkn : ∀ i' ∈ Finset.range (n + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i' Φ).toSection x)
          * ∑ l ∈ Finset.range (n + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 l W33).toSection x) ≤
        SΦ i' * ∑ l ∈ Finset.range (n + 1), fr ^ 2 * (C_base l * Gw l) := by
      intro i' hi'
      refine mul_le_mul (hSΦ i' x) ?_
        (Finset.sum_nonneg fun l _ => riemannianFiberNormSq_nonneg _ _ _ _ _) (hSΦ_nn i')
      calc (∑ l ∈ Finset.range (n + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 l W33).toSection x))
          ≤ ∑ l ∈ Finset.range (n + 1 - i'), fr ^ 2 * (C_base l * Gw l) :=
            Finset.sum_le_sum (fun l hl => hW33_pt l (by
              have := Finset.mem_range.mp hl; omega) x)
        _ ≤ ∑ l ∈ Finset.range (n + 1), fr ^ 2 * (C_base l * Gw l) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun z hz => Finset.mem_range.mpr
                (lt_of_lt_of_le (Finset.mem_range.mp hz) (Nat.sub_le (n + 1) i')))
              (fun l _ _ => mul_nonneg (sq_nonneg fr)
                (mul_nonneg (hC_base_nn l) (hGw_nn l)))
    refine le_trans (Finset.sum_le_sum hkn) (le_of_eq ?_)
    rw [← Finset.sum_mul]
  have hΦn := hSΦ n x
  linarith [hsplit, happ, hΦn]

private theorem connectionDifferenceVariationTrace_lowOrder_jetL2_succ
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ F : ℕ → ℝ), (∀ n, 0 ≤ Λ n) ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ n : ℕ, n ≤ 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 n
              (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤ Λ n) ∧
        (∀ i : ℕ, i ≤ a + 1 →
          ∑ q ∈ Finset.range (i + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 q (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
              F i) := by
  classical
  obtain ⟨ΛCsup, FC, hΛCsup_nn, hFC_nn, hCgen⟩ :=
    cometricCastG0_sup_and_jetL2_bound (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨ΛClow, hΛClow_nn, hClow⟩ :=
    cometricCastG0_riemannianFiberNormSq_lowOrder_le (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨ΛX, FX, hΛX_nn, hFX_nn, hXgen⟩ :=
    connectionDifferenceLoweredVariation_lowOrder_jetL2_succ (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  have hTA_ex : ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g₀ 3 1) (T : SmoothCcTensor g₀ 0 3)
        (ΛS' ΛT' : ℝ), 0 ≤ ΛS' → 0 ≤ ΛT' →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x (S.toSection x) ≤ ΛS' ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x (T.toSection x) ≤ ΛT' ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ i ∈ Finset.range (q + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i S).toSection x)
                * ∑ l ∈ Finset.range (q + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ i ∈ Finset.range (q + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i S).toSection x)
                * ∑ l ∈ Finset.range (q + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            C * (ΛT' ^ 2 * ∑ i ∈ Finset.range (q + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i S‖ ^ 2
                + ΛS' ^ 2 * ∑ l ∈ Finset.range (q + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l T‖ ^ 2) := by
    intro q
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 3 0 1 3 q
    exact ⟨C, hC_nn, fun S T ΛS' ΛT' h1 h2 h3 h4 => hC S T ΛS' ΛT' h1 h2 h3 h4⟩
  choose CT hCT_nn hCT using hTA_ex
  refine ⟨fun n => diagonalGridGrowthFactor (E := E) n *
      ((∑ i' ∈ Finset.range (n + 1), ΛClow i') * (∑ l ∈ Finset.range (n + 1), ΛX l)),
    fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (CT q * (ΛX 0 * FC q + ΛCsup ^ 2 * FX q)),
    fun n => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) n)
      (mul_nonneg (Finset.sum_nonneg fun i' _ => hΛClow_nn i')
        (Finset.sum_nonneg fun l _ => hΛX_nn l)),
    fun i => Finset.sum_nonneg fun q _ => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) q)
      (mul_nonneg (hCT_nn q) (add_nonneg (mul_nonneg (hΛX_nn 0) (hFC_nn q))
        (mul_nonneg (sq_nonneg _) (hFX_nn q)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hCsup, hCsum⟩ := hCgen g₁ P hδ_le hδ htie hPball
  obtain ⟨hXlow, hXsum⟩ := hXgen g₁ P htie hδ_le hδ0 hδ hPball
  have hform : Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 1 (cometricDoubleTraceCast (I := I) g₀ g₁)
        (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg) := rfl
  refine ⟨?_, ?_⟩
  · intro n hn x
    rw [hform]
    refine le_trans (DifferentialGeometry.Analysis.Spectral.operatorFieldApplication_iteratedCovGrad_diagonalProductGrid_le (I := I)
      (M := M) g₀ 3 1
      (cometricDoubleTraceCast (I := I) g₀ g₁)
        (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg) n x) ?_
    refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) n)
    have hkn : ∀ i' ∈ Finset.range (n + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i'
              (cometricDoubleTraceCast (I := I) g₀ g₁)).toSection x)
          * ∑ l ∈ Finset.range (n + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l
                  (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
        ΛClow i' * ∑ l ∈ Finset.range (n + 1), ΛX l := by
      intro i' hi'
      have hi'n : i' ≤ n := by have := Finset.mem_range.mp hi'; omega
      refine mul_le_mul (hClow g₁ P htie hδ_le hδ0 hδ hPball i' (by omega) x) ?_
        (Finset.sum_nonneg fun l _ => riemannianFiberNormSq_nonneg _ _ _ _ _) (hΛClow_nn i')
      calc (∑ l ∈ Finset.range (n + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l
                (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).toSection x))
          ≤ ∑ l ∈ Finset.range (n + 1 - i'), ΛX l :=
            Finset.sum_le_sum (fun l hl => hXlow l (by
              have := Finset.mem_range.mp hl; omega) x)
        _ ≤ ∑ l ∈ Finset.range (n + 1), ΛX l :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun z hz => Finset.mem_range.mpr
                (lt_of_lt_of_le (Finset.mem_range.mp hz) (Nat.sub_le (n + 1) i')))
              (fun l _ _ => hΛX_nn l)
    refine le_trans (Finset.sum_le_sum hkn) (le_of_eq ?_)
    rw [← Finset.sum_mul]
  · intro i hi
    have hterm : ∀ q ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 q (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
          diagonalGridGrowthFactor (E := E) q * (CT q * (ΛX 0 * FC q + ΛCsup ^ 2 * FX q)) := by
      intro q hq
      have hq_le : q ≤ a + 1 := by have := Finset.mem_range.mp hq; omega
      have hX0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
          ((Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤ (Real.sqrt (ΛX 0)) ^
            2 := by
        intro x
        rw [Real.sq_sqrt (hΛX_nn 0)]
        have h := hXlow 0 (by omega) x
        simpa only [CovariantGradient.iteratedCovGrad_zero] using h
      obtain ⟨hgrid_int, hgrid_bound⟩ := hCT q (cometricDoubleTraceCast (I := I) g₀ g₁)
        (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg) ΛCsup (Real.sqrt (ΛX 0)) hΛCsup_nn
        (Real.sqrt_nonneg _) hCsup hX0
      rw [hform]
      have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
        0 (1 + q)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 q
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 1 (cometricDoubleTraceCast (I := I) g₀ g₁)
            (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)))
        (fun x => diagonalGridGrowthFactor (E := E) q *
          ∑ n ∈ Finset.range (q + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + n) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n
                  (cometricDoubleTraceCast (I := I) g₀ g₁)).toSection x)
              * ∑ l ∈ Finset.range (q + 1 - n),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l
                      (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).toSection x))
        (hgrid_int.const_mul (diagonalGridGrowthFactor (E := E) q))
        (fun x => DifferentialGeometry.Analysis.Spectral.operatorFieldApplication_iteratedCovGrad_diagonalProductGrid_le (I := I)
          (M := M) g₀ 3 1
          (cometricDoubleTraceCast (I := I) g₀ g₁)
            (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg) q x)
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) q)
      refine le_trans hgrid_bound ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCT_nn q)
      have h1 : (Real.sqrt (ΛX 0)) ^ 2 = ΛX 0 := Real.sq_sqrt (hΛX_nn 0)
      rw [h1]
      have e1 : ΛX 0 * (∑ n ∈ Finset.range (q + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 n (cometricDoubleTraceCast (I := I) g₀ g₁)‖ ^ 2) ≤
          ΛX 0 * FC q := mul_le_mul_of_nonneg_left (hCsum q hq_le) (hΛX_nn 0)
      have e2 : ΛCsup ^ 2 * (∑ l ∈ Finset.range (q + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)‖ ^
            2) ≤
          ΛCsup ^ 2 * FX q := mul_le_mul_of_nonneg_left (hXsum q hq_le) (sq_nonneg ΛCsup)
      linarith [e1, e2]
    exact Finset.sum_le_sum hterm

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceRaisedSlot0_eq_connectionDifferenceSection
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (n : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
          (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) := by
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
          (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)).toSection x)
      = riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))).toSection x) := by
        rw [Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0]
        exact riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀
          1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)) n x
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x) :=
        Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
          (Equiv.swap (1 : Fin 3) 2) (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) n x
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) :=
        metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ n x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma norm_iteratedCovGrad_connectionDifferenceRaisedEndomorphism_eq_connectionDifferenceSection (g₀ g₁ : SmoothRiemannianMetric I M) (n : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ := by
  refine DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceRaisedSlot0_eq_connectionDifferenceSection (I := I)
    (M := M) g₀ g₁ n x

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceVariationTraceGrad_eq_succ
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
          (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + (i + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 (i + 1)
          (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
          (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
      = riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 1
              (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg))).toSection x) := by
        rw [Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm]
        exact Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
          (Equiv.swap (0 : Fin 2) 1)
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 1 (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)) i x
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + (i + 1)) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 (i + 1)
            (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)).toSection x) :=
        Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 0 1 i
          (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg) x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm_iteratedCovGrad_norm_eq_succ (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (i : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
      (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 (i + 1) (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)‖ := by
  refine DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceVariationTraceGrad_eq_succ (I := I) (M := M)
    g₀ g₁ g_bg i x

private theorem deTurckVectorFieldCovariantDerivativeEndomorphismInsertLowered_order0_jetL2
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ0 : ℝ) (F : ℕ → ℝ), 0 ≤ Λ0 ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
            ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤ Λ0) ∧
        (∀ i : ℕ, i ≤ a →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I) (M := M) g₀ g₁ g_bg)‖ ^
            2 ≤
            F i) := by
  classical
  obtain ⟨ΛO, FO, hΛO_nn, hFO_nn, hOgen⟩ :=
    connectionDifferenceVariationTrace_lowOrder_jetL2_succ (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  obtain ⟨ΛCd, FCd, hΛCd_nn, hFCd_nn, hCdgen⟩ :=
    connectionDifferenceSection_lowOrder_jetL2_succ (I := I) (M := M) g₀ a ha_super hR hδ₀
  have hTA_ex : ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g₀ 1 2) (T : SmoothCcTensor g₀ 0 1)
        (ΛS' ΛT' : ℝ), 0 ≤ ΛS' → 0 ≤ ΛT' →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (S.toSection x) ≤ ΛS' ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 1 x (T.toSection x) ≤ ΛT' ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ i ∈ Finset.range (q + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i S).toSection x)
                * ∑ l ∈ Finset.range (q + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ i ∈ Finset.range (q + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i S).toSection x)
                * ∑ l ∈ Finset.range (q + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            C * (ΛT' ^ 2 * ∑ i ∈ Finset.range (q + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i S‖ ^ 2
                + ΛS' ^ 2 * ∑ l ∈ Finset.range (q + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 l T‖ ^ 2) := by
    intro q
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 1 0 2 1 q
    exact ⟨C, hC_nn, fun S T ΛS' ΛT' h1 h2 h3 h4 => hC S T ΛS' ΛT' h1 h2 h3 h4⟩
  choose CT hCT_nn hCT using hTA_ex
  refine ⟨2 * ΛO 1 + 2 * (diagonalGridGrowthFactor (E := E) 0 * (ΛCd 0 * ΛO 0)),
    fun i => 2 * FO (i + 1) +
      2 * (diagonalGridGrowthFactor (E := E) i * (CT i * (ΛO 0 * FCd i + ΛCd 0 * FO i))),
    add_nonneg (mul_nonneg (by norm_num) (hΛO_nn 1))
      (mul_nonneg (by norm_num) (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) 0)
        (mul_nonneg (hΛCd_nn 0) (hΛO_nn 0)))),
    fun i => add_nonneg (mul_nonneg (by norm_num) (hFO_nn (i + 1)))
      (mul_nonneg (by norm_num) (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
        (mul_nonneg (hCT_nn i) (add_nonneg (mul_nonneg (hΛO_nn 0) (hFCd_nn i))
          (mul_nonneg (hΛCd_nn 0) (hFO_nn i)))))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hOlow, hOsum⟩ := hOgen g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hCdlow, hCdsum⟩ := hCdgen g₁ P htie hδ_le hδ0 hδ hPball
  have hwCAlow : ∀ n : ℕ, n ≤ 1 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
          (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)).toSection x) ≤
      ΛCd n := by
    intro n hn x
    rw [riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceRaisedSlot0_eq_connectionDifferenceSection (I := I)
      (M := M) g₀ g₁ n x]
    exact hCdlow n hn x
  have hwCAsum : ∀ i : ℕ, i ≤ a + 1 →
      ∑ q ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 q (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
          FCd i := by
    intro i hi
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun q _ => ?_))) (hCdsum i hi)
    rw [norm_iteratedCovGrad_connectionDifferenceRaisedEndomorphism_eq_connectionDifferenceSection (I := I) (M := M) g₀ g₁ q]
  have hBform : Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I) (M := M) g₀ g₁ g_bg =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 2 (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)
        (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg) := rfl
  have hBlow : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤
      diagonalGridGrowthFactor (E := E) 0 * (ΛCd 0 * ΛO 0) := by
    intro x
    have hg := DifferentialGeometry.Analysis.Spectral.operatorFieldApplication_iteratedCovGrad_diagonalProductGrid_le (I := I) (M := M)
      g₀ 1 2
      (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁) (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)
        0 x
    have hgoal : riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I) (M := M) g₀ g₁ g_bg).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 2
              (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)
              (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg))).toSection x) := by
      rw [hBform, CovariantGradient.iteratedCovGrad_zero]
    rw [hgoal]
    refine le_trans hg ?_
    have hsum0 : (∑ i ∈ Finset.range (0 + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
              (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)).toSection x)
          * ∑ l ∈ Finset.range (0 + 1 - i),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 l
                  (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)).toSection x)) ≤
        ΛCd 0 * ΛO 0 := by
      rw [Finset.sum_range_one, Finset.sum_range_one]
      exact mul_le_mul (hwCAlow 0 (by omega) x) (hOlow 0 (by omega) x)
        (riemannianFiberNormSq_nonneg _ _ _ _ _) (hΛCd_nn 0)
    exact mul_le_mul_of_nonneg_left hsum0 (operatorFieldApplicationGdiag_nonneg (E := E) 0)
  have hBsum : ∀ i : ℕ, i ≤ a →
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
        (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
        diagonalGridGrowthFactor (E := E) i * (CT i * (ΛO 0 * FCd i + ΛCd 0 * FO i)) := by
    intro i hi
    have hO0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 1 x
        ((Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤ (Real.sqrt (ΛO 0)) ^ 2 := by
      intro x
      rw [Real.sq_sqrt (hΛO_nn 0)]
      have h := hOlow 0 (by omega) x
      simpa only [CovariantGradient.iteratedCovGrad_zero] using h
    have hCA0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
        ((Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁).toSection x) ≤ (Real.sqrt (ΛCd 0)) ^
          2 := by
      intro x
      rw [Real.sq_sqrt (hΛCd_nn 0)]
      have h := hwCAlow 0 (by omega) x
      simpa only [CovariantGradient.iteratedCovGrad_zero] using h
    obtain ⟨hgrid_int, hgrid_bound⟩ := hCT i (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)
      (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg) (Real.sqrt (ΛCd 0)) (Real.sqrt (ΛO 0))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hCA0 hO0
    rw [hBform]
    have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
      0 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 2
          (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)
          (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)))
      (fun x => diagonalGridGrowthFactor (E := E) i *
        ∑ n ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
                (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)).toSection x)
            * ∑ l ∈ Finset.range (i + 1 - n),
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + l) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 l
                    (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)).toSection x))
      (hgrid_int.const_mul (diagonalGridGrowthFactor (E := E) i))
      (fun x => DifferentialGeometry.Analysis.Spectral.operatorFieldApplication_iteratedCovGrad_diagonalProductGrid_le (I := I) (M := M)
        g₀ 1 2
        (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)
          (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg) i x)
    refine le_trans hkey ?_
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
    refine le_trans hgrid_bound ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCT_nn i)
    rw [Real.sq_sqrt (hΛO_nn 0), Real.sq_sqrt (hΛCd_nn 0)]
    have e1 : ΛO 0 * (∑ n ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
        ΛO 0 * FCd i := mul_le_mul_of_nonneg_left (hwCAsum i (by omega)) (hΛO_nn 0)
    have e2 : ΛCd 0 * (∑ l ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 l (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2) ≤
        ΛCd 0 * FO i := mul_le_mul_of_nonneg_left (hOsum i (by omega)) (hΛCd_nn 0)
    linarith [e1, e2]
  refine ⟨?_, ?_⟩
  · intro x
    have hA0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤ ΛO 1 := by
      have h := riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceVariationTraceGrad_eq_succ (I := I)
        (M := M) g₀ g₁ g_bg 0 x
      have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
              (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
        rw [CovariantGradient.iteratedCovGrad_zero]
      rw [h0, h]
      exact hOlow 1 (by omega) x
    have hsplit : riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
            ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg).toSection x)
          + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
            ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I) (M := M) g₀ g₁ g_bg).toSection x) := by
      rw [Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin]
      rw [show ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg +
            Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I) (M := M) g₀ g₁ g_bg).toSection x) =
          (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg).toSection x +
            (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I) (M := M) g₀ g₁ g_bg).toSection x from by
        rw [SmoothCcTensor.toSection_add]; rfl]
      exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 2 x _ _
    linarith [hsplit, hA0, hBlow x]
  · intro i hi
    have hAi : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
        (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤ FO (i + 1) := by
      rw [deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm_iteratedCovGrad_norm_eq_succ (I := I) (M := M) g₀ g₁ g_bg i]
      refine le_trans ?_ (hOsum (i + 1) (by omega))
      exact Finset.single_le_sum
        (f := fun q => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 q
          (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2)
        (fun q _ => sq_nonneg _) (Finset.mem_range.mpr (by omega))
    have hBi := hBsum i hi
    have htri : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
      (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I) (M := M) g₀ g₁ g_bg)‖ ≤
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
          (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg)‖ +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
            (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I) (M := M) g₀ g₁ g_bg)‖ := by
      rw [Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin, iteratedCovGrad_add]
      exact norm_add_le _ _
    nlinarith only [htri, hAi, hBi,
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
        (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg)),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
        (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I) (M := M) g₀ g₁ g_bg)),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
        (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I) (M := M) g₀ g₁ g_bg)),
      sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
          (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I) (M := M) g₀ g₁ g_bg)‖ -
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
          (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I) (M := M) g₀ g₁ g_bg)‖)]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert_iteratedCovGrad_fiber_norm_sq_eq_bilin
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
          (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
  rw [Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise (I := I) (M := M) g₀ g₁ g_bg]
  exact riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 0
    (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I) (M := M) g₀ g₁ g_bg) i x

omit [I.Boundaryless] in
private lemma deTurckVectorFieldCovariantDerivativeEndomorphismInsert_iteratedCovGrad_norm_eq_bilin (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (i : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I) (M := M) g₀ g₁ g_bg)‖ := by
  refine DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact deTurckVectorFieldCovariantDerivativeEndomorphismInsert_iteratedCovGrad_fiber_norm_sq_eq_bilin
    (I := I) (M := M) g₀ g₁ g_bg i x

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain) in
theorem deTurckVectorFieldCovariantDerivativeEndomorphismInsert_metricPerturbationPath_order0_ballUniform
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
              ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg).toSection x) ≤ Λ := by
  obtain ⟨Λ0, F, hΛ0_nn, hF_nn, hgen⟩ :=
    deTurckVectorFieldCovariantDerivativeEndomorphismInsertLowered_order0_jetL2 (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  refine ⟨Λ0, hΛ0_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball s hs x
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
      ((1 - s) * δ' + s * δ) :=
    convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
  have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
    have e1 : (1 - s) * δ' ≤ (1 - s) * δ₀ := mul_le_mul_of_nonneg_left hδ'_le h1ms
    have e2 : s * δ ≤ s * δ₀ := mul_le_mul_of_nonneg_left hδ_le hs0
    have e3 : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
    linarith [e1, e2, e3]
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
    fun y v w =>
      metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    intro j hj
    have heq : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
        = (1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
          + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
      rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
        iteratedCovGrad_add, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
    rw [heq]
    calc ‖(1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
        ≤ ‖(1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + ‖s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
      _ = (1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
            (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
      _ = R := by ring
  have hδP0 : 0 ≤ (1 - s) * δ' + s * δ := by
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x, v ≠ 0 := by
      have : Nontrivial (TangentSpace I x) := by
        have hfr : 0 < Module.finrank ℝ (TangentSpace I x) := by
          have heq : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
          rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
        exact Module.nontrivial_of_finrank_pos hfr
      exact exists_ne 0
    have hpos : 0 < g₀.inner x v v := g₀.pos x v hv
    have hbound := hδP x v v
    have hsqrt_pos : 0 < Real.sqrt (g₀.inner x v v) := Real.sqrt_pos.mpr hpos
    have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀
        (convexPerturbation (I := I) g₀ T T' s) x v v| := abs_nonneg _
    by_contra hδc
    have hδc' : (1 - s) * δ' + s * δ < 0 := lt_of_not_ge hδc
    have hrhs_neg : ((1 - s) * δ' + s * δ) * Real.sqrt (g₀.inner x v v) *
        Real.sqrt (g₀.inner x v v) < 0 := by
      have h1 : ((1 - s) * δ' + s * δ) * Real.sqrt (g₀.inner x v v) < 0 :=
        mul_neg_of_neg_of_pos hδc' hsqrt_pos
      exact mul_neg_of_neg_of_pos h1 hsqrt_pos
    linarith [le_trans habs_nn hbound]
  have htr :=
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert_iteratedCovGrad_fiber_norm_sq_eq_bilin
    (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg 0 x
  have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
      ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + 0) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 0
          (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)).toSection x) := by
    rw [CovariantGradient.iteratedCovGrad_zero]
  rw [h0, htr]
  have hval := (hgen (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball).1 x
  have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
        (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          g_bg)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg).toSection x) := by
    rw [CovariantGradient.iteratedCovGrad_zero]
  rw [h1]
  exact hval

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain) in
theorem deTurckVectorFieldCovariantDerivativeEndomorphismInsert_path_iteratedCovGrad_norm_sq_bound
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2 ≤ P i := by
  classical
  obtain ⟨Λ0, F, hΛ0_nn, hF_nn, hgen⟩ :=
    deTurckVectorFieldCovariantDerivativeEndomorphismInsertLowered_order0_jetL2 (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  refine ⟨F, hF_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  by_cases hMne : Nonempty M
  · obtain ⟨x₀⟩ := hMne
    have hs0 : (0 : ℝ) ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
    have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
        ((1 - s) * δ' + s * δ) :=
      convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
    have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
      have e1 : (1 - s) * δ' ≤ (1 - s) * δ₀ := mul_le_mul_of_nonneg_left hδ'_le h1ms
      have e2 : s * δ ≤ s * δ₀ := mul_le_mul_of_nonneg_left hδ_le hs0
      have e3 : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
      linarith [e1, e2, e3]
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
      fun y v w =>
        metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
          (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
    have hPball : ∀ j : ℕ, j ≤ a + 2 →
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
      intro j hj
      have heq : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
          = (1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
        rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
          iteratedCovGrad_add, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
      rw [heq]
      calc ‖(1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
              + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
          ≤ ‖(1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + ‖s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
        _ = (1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg h1ms, abs_of_nonneg hs0]
        _ ≤ (1 - s) * R + s * R :=
            add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
              (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
        _ = R := by ring
    have hδP0 : 0 ≤ (1 - s) * δ' + s * δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδP x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀
          (convexPerturbation (I := I) g₀ T T' s) x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : (1 - s) * δ' + s * δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : ((1 - s) * δ' + s * δ) * Real.sqrt (g₀.inner x₀ v v) *
          Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : ((1 - s) * δ' + s * δ) * Real.sqrt (g₀.inner x₀ v v) < 0 :=
          mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    rw [deTurckVectorFieldCovariantDerivativeEndomorphismInsert_iteratedCovGrad_norm_eq_bilin (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg i]
    exact (hgen (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball).2 i hi
  · have hem : IsEmpty M := not_nonempty_iff.mp hMne
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    rw [hz]
    have := hF_nn i
    nlinarith only [hF_nn i]

section DeTurckLieCovariantDerivativeInsertionTopOrder

private lemma sum_shift_le (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) (m c : ℕ) :
    ∑ i ∈ Finset.range m, g (i + c) ≤ ∑ j ∈ Finset.range (m + c), g j := by
  classical
  have hsub :
      (Finset.range m).map ⟨fun i => i + c, fun _ _ h => Nat.add_right_cancel h⟩ ⊆
        Finset.range (m + c) := by
    intro j hj
    rw [Finset.mem_map] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rw [Finset.mem_range] at hi ⊢
    change i + c < m + c
    omega
  calc ∑ i ∈ Finset.range m, g (i + c)
      = ∑ j ∈ (Finset.range m).map
          ⟨fun i => i + c, fun _ _ h => Nat.add_right_cancel h⟩, g j := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ j ∈ Finset.range (m + c), g j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hg j)

private lemma jetL2_sum_lowShift
    (a p q : ℕ) (Ktop : ℝ) (hKtop : 0 ≤ Ktop) (Kc : ℕ → ℝ) (hKc : ∀ i, 0 ≤ Kc i)
    (f w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hper : ∀ i, i ≤ a →
        f i ≤ Ktop * w (i + p) + Kc i * (1 + ∑ j ∈ Finset.range (i + q), w j)) :
    ∑ i ∈ Finset.range (a + 1), f i ≤
      Ktop * (∑ j ∈ Finset.range (a + 1 + p), w j) +
      (∑ i ∈ Finset.range (a + 1), Kc i) * (1 + ∑ j ∈ Finset.range (a + q), w j) := by
  refine le_trans (Finset.sum_le_sum (fun i hi =>
    hper i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) ?_
  rw [Finset.sum_add_distrib]
  have hB : (∑ i ∈ Finset.range (a + 1), Ktop * w (i + p)) ≤
      Ktop * ∑ j ∈ Finset.range (a + 1 + p), w j := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_shift_le w hw (a + 1) p) hKtop
  have hA : (∑ i ∈ Finset.range (a + 1), Kc i * (1 + ∑ j ∈ Finset.range (i + q), w j)) ≤
      (∑ i ∈ Finset.range (a + 1), Kc i) * (1 + ∑ j ∈ Finset.range (a + q), w j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine mul_le_mul_of_nonneg_left ?_ (hKc i)
    have hsub : Finset.range (i + q) ⊆ Finset.range (a + q) := by
      intro y hy; rw [Finset.mem_range] at hy ⊢; omega
    have hss : ∑ j ∈ Finset.range (i + q), w j ≤ ∑ j ∈ Finset.range (a + q), w j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hw j)
    linarith
  linarith [hA, hB]

lemma sum_mul_antidiagonalTupleGrid_le_count_product_sum_mul_window (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (j : ℕ) :
    ∑ k ∈ Finset.range j,
        b (j - k) * Combinatorics.compositionGrid b (k + 1) ≤
      (∑ k ∈ Finset.range j,
          Combinatorics.compositionGridCount (j - k) *
            Combinatorics.compositionGridCount (k + 1)) *
        Sobolev.antidiagonalTupleGridWindow b (j + 2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  have hg_nn : 0 ≤ Combinatorics.compositionGrid b (k + 1) :=
    Combinatorics.compositionGrid_nonneg b hb (k + 1)
  have h1 : b (j - k) ≤ Combinatorics.compositionGrid b (j - k) := by
    have hsf := Combinatorics.single_factor_mul_compositionGrid_le b hb 0 (j - k) (by omega)
    rwa [Combinatorics.compositionGrid_zero, mul_one, Nat.zero_add] at hsf
  have h2 : Combinatorics.compositionGrid b (j - k) *
      Combinatorics.compositionGrid b (k + 1) ≤
      (Combinatorics.compositionGridCount (j - k) *
        Combinatorics.compositionGridCount (k + 1)) *
        Combinatorics.compositionGrid b ((j - k) + (k + 1)) :=
    Combinatorics.compositionGrid_mul_le b hb (j - k) (k + 1)
  have h3 : Combinatorics.compositionGrid b ((j - k) + (k + 1)) ≤
      Sobolev.antidiagonalTupleGridWindow b (j + 2) := by
    rw [show (j - k) + (k + 1) = j + 1 from by omega]
    exact Sobolev.antidiagonalTupleGrid_le_window b hb (by omega)
  calc b (j - k) * Combinatorics.compositionGrid b (k + 1)
      ≤ Combinatorics.compositionGrid b (j - k) *
          Combinatorics.compositionGrid b (k + 1) :=
        mul_le_mul_of_nonneg_right h1 hg_nn
    _ ≤ (Combinatorics.compositionGridCount (j - k) *
          Combinatorics.compositionGridCount (k + 1)) *
          Combinatorics.compositionGrid b ((j - k) + (k + 1)) := h2
    _ ≤ (Combinatorics.compositionGridCount (j - k) *
          Combinatorics.compositionGridCount (k + 1)) *
          Sobolev.antidiagonalTupleGridWindow b (j + 2) :=
        mul_le_mul_of_nonneg_left h3
          (mul_nonneg (Combinatorics.compositionGridCount_nonneg _)
            (Combinatorics.compositionGridCount_nonneg _))

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem exists_riemannianFiberNormSq_connectionDifference_topsep
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ j, 0 ≤ Kc j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm
          (I := I) g₀ P) δ)
        (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
          Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (j + 1) P).toSection x) +
          Kc j * Sobolev.antidiagonalTupleGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (j + 2) := by
  classical
  obtain ⟨Kt0, hKt0_nn, Kc0, hKc0_nn, hbot⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_topOrderSeparated_le (I := I) (M := M) g₀ hδ₀
  refine ⟨2 * Kt0, mul_nonneg (by norm_num) hKt0_nn,
    fun j => 2 * Kc0 j * (∑ k ∈ Finset.range j,
      Combinatorics.compositionGridCount (j - k) *
        Combinatorics.compositionGridCount (k + 1)),
    fun j => mul_nonneg (mul_nonneg (by norm_num) (hKc0_nn j))
      (Finset.sum_nonneg fun k _ =>
        mul_nonneg (Combinatorics.compositionGridCount_nonneg _)
          (Combinatorics.compositionGridCount_nonneg _)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound j x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  have heng := hbot g₁ P htie hδ_le hδ0 hbound j x
  set Hd : SmoothCcTensor g₀ 1 (2 + j) :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + j)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (raisedKoszul (I := I) g₀ g₁))
      (sharpFlatEndoCc (I := I) g₀ g₁) with hHd_def
  have hhead : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x (Hd.toSection x) ≤
      Kt0 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (j + 1) P).toSection x) := heng.1
  have hrem := heng.2
  have hsplit : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x (Hd.toSection x) +
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) -
          Hd).toSection x) := by
    have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (2 + j) x
      (Hd.toSection x)
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) - Hd).toSection x)
    have key :
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x =
          Hd.toSection x +
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) -
              Hd).toSection x := by
      simp only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
      abel
    rw [key]
    exact hadd
  have hrem2 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) - Hd).toSection x) ≤
      Kc0 j * ((∑ k ∈ Finset.range j,
        Combinatorics.compositionGridCount (j - k) *
          Combinatorics.compositionGridCount (k + 1)) *
        Sobolev.antidiagonalTupleGridWindow b (j + 2)) :=
    le_trans hrem (mul_le_mul_of_nonneg_left (sum_mul_antidiagonalTupleGrid_le_count_product_sum_mul_window b hb j) (hKc0_nn j))
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
      ≤ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x (Hd.toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) -
            Hd).toSection x) := hsplit
    _ ≤ 2 * (Kt0 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (j + 1) P).toSection x)) +
        2 * (Kc0 j * ((∑ k ∈ Finset.range j,
          Combinatorics.compositionGridCount (j - k) *
            Combinatorics.compositionGridCount (k + 1)) *
          Sobolev.antidiagonalTupleGridWindow b (j + 2))) := by
          linarith [hhead, hrem2]
    _ = (2 * Kt0) * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (j + 1) P).toSection x) +
        (2 * Kc0 j * (∑ k ∈ Finset.range j,
          Combinatorics.compositionGridCount (j - k) *
            Combinatorics.compositionGridCount (k + 1))) *
          Sobolev.antidiagonalTupleGridWindow b (j + 2) := by ring

private theorem connectionDifference_L2_topsep
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ n : ℕ, n ≤ a + 1 →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 ≤
            Ktop * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 + C n := by
  classical
  obtain ⟨Ktop_pt, hKtop_pt_nn, Kc_pt, hKc_pt_nn, hpt⟩ :=
    exists_riemannianFiberNormSq_connectionDifference_topsep (I := I) (M := M) g₀ hδ₀
  obtain ⟨K, hK_nn, hKint⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨Ktop_pt, hKtop_pt_nn,
    fun n => Kc_pt n * ∑ k ∈ Finset.range (n + 2), K k * (1 + ((k : ℝ) + 1) * R ^ 2),
    fun n => mul_nonneg (hKc_pt_nn n)
      (Finset.sum_nonneg fun k _ => mul_nonneg (hK_nn k) (by positivity)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball n hn
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  have hAG : ∀ k : ℕ, k ≤ a + 2 →
      MeasureTheory.Integrable (fun x => Combinatorics.compositionGrid
          (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) k)
          (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
        (∫ x, Combinatorics.compositionGrid
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) k
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
          K k * (1 + ((k : ℝ) + 1) * R ^ 2) := by
    intro k hk
    have hExpand : (fun x => Combinatorics.compositionGrid
          (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) k)
        = (fun x => ∑ m ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple m k,
            ∏ i : Fin m, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e i) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e i) P).toSection x)) := by
      funext x; rw [Combinatorics.compositionGrid]
    rw [hExpand]
    obtain ⟨hint, hbd⟩ := hKint P hPball k
    refine ⟨hint, le_trans hbd ?_⟩
    have hsum : (∑ j ∈ Finset.range (k + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ ((k : ℝ) + 1) * R ^ 2 := by
      calc ∑ j ∈ Finset.range (k + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2
          ≤ ∑ j ∈ Finset.range (k + 1), R ^ 2 := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hjk : j ≤ a + 2 :=
              le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk
            have hb := hPball j hjk
            nlinarith only [norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P), hb, hR]
        _ = ((k : ℝ) + 1) * R ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (by linarith [hsum]) (hK_nn k)
  have hwin_int : MeasureTheory.Integrable (fun x => Sobolev.antidiagonalTupleGridWindow
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (n + 2))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    simp only [Sobolev.antidiagonalTupleGridWindow]
    refine MeasureTheory.integrable_finsetSum _ (fun k hk => (hAG k ?_).1)
    have := Finset.mem_range.mp hk; omega
  have hwin_bd : (∫ x, Sobolev.antidiagonalTupleGridWindow
      (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (n + 2)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
      ∑ k ∈ Finset.range (n + 2), K k * (1 + ((k : ℝ) + 1) * R ^ 2) := by
    simp only [Sobolev.antidiagonalTupleGridWindow]
    rw [MeasureTheory.integral_finsetSum _ (fun k hk => (hAG k (by
      have := Finset.mem_range.mp hk; omega)).1)]
    refine Finset.sum_le_sum (fun k hk => (hAG k ?_).2)
    have := Finset.mem_range.mp hk; omega
  have htop_int : MeasureTheory.Integrable (fun x =>
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (n + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 0 (2 + (n + 1))
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P)
  have hbridge := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 1 (2 + n)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))
    (fun x => Ktop_pt * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (n + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P).toSection x)
      + Kc_pt n * Sobolev.antidiagonalTupleGridWindow
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (n + 2))
    ((htop_int.const_mul Ktop_pt).add (hwin_int.const_mul (Kc_pt n)))
    (fun x => hpt g₁ P htie hδ_le hδ0 hδ n x)
  rw [MeasureTheory.integral_add (htop_int.const_mul Ktop_pt) (hwin_int.const_mul (Kc_pt n)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hbridge
  have hnormsq : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (n + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀) := by
    rw [SmoothCcTensor.norm_def, Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  calc ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2
      ≤ Ktop_pt * (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (n + 1)) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
        + Kc_pt n * (∫ x, Sobolev.antidiagonalTupleGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (n + 2)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) := hbridge
    _ = Ktop_pt * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2
        + Kc_pt n * (∫ x, Sobolev.antidiagonalTupleGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (n + 2)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) := by rw [hnormsq]
    _ ≤ Ktop_pt * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2
        + Kc_pt n * ∑ k ∈ Finset.range (n + 2), K k * (1 + ((k : ℝ) + 1) * R ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hwin_bd (hKc_pt_nn n)
        linarith [hmul]

private theorem wXi_L2_topsep
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ n : ℕ, n ≤ a + 1 →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
            (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
            Ktop * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 + C n := by
  classical
  obtain ⟨Ktop_cd, hKtop_cd_nn, C_cd, hC_cd_nn, hcd⟩ :=
    connectionDifference_L2_topsep (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨2 * Ktop_cd, mul_nonneg (by norm_num) hKtop_cd_nn,
    fun n => 2 * C_cd n +
      2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)‖ ^ 2,
    fun n => add_nonneg (mul_nonneg (by norm_num) (hC_cd_nn n))
      (mul_nonneg (by norm_num) (sq_nonneg _)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball n hn
  have hA : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤
      Ktop_cd * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 + C_cd n := by
    rw [norm_iteratedCovGrad_connectionDifferenceLoweredCc_eq_connectionDifferenceSection (I := I) (M := M) g₀ g₁ n]
    exact hcd g₁ P htie hδ_le hδ0 hδ hPball n hn
  have htri : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
    (M := M) g₀ g₁ g_bg)‖ ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ +
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)‖ := by
    rw [Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff, iteratedCovGrad_sub]
    exact norm_sub_le _ _
  nlinarith only [htri, hA,
    norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
      (M := M) g₀ g₁ g_bg)),
    norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)),
    norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)),
    sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ -
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)‖)]

lemma sum_antidiagonal_mul_le_triangular_sum
    (A B : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ l, 0 ≤ B l) (n : ℕ) :
    ∑ k ∈ Finset.range n, A (n - k) * B k ≤
      ∑ i ∈ Finset.range (n + 1), A i * ∑ l ∈ Finset.range (n + 1 - i), B l := by
  calc ∑ k ∈ Finset.range n, A (n - k) * B k
      ≤ ∑ k ∈ Finset.range n,
          A (n - k) * ∑ l ∈ Finset.range (n + 1 - (n - k)), B l := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        rw [Finset.mem_range] at hk
        refine mul_le_mul_of_nonneg_left ?_ (hA (n - k))
        exact Finset.single_le_sum (fun l _ => hB l)
          (Finset.mem_range.mpr (by omega))
    _ = ∑ k ∈ Finset.range n,
          A (k + 1) * ∑ l ∈ Finset.range (n + 1 - (k + 1)), B l := by
        rw [← Finset.sum_range_reflect
          (fun k => A (k + 1) * ∑ l ∈ Finset.range (n + 1 - (k + 1)), B l) n]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [Finset.mem_range] at hk
        have hk1 : n - 1 - k + 1 = n - k := by omega
        rw [hk1]
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          A i * ∑ l ∈ Finset.range (n + 1 - i), B l :=
        sum_shift_le (fun i => A i * ∑ l ∈ Finset.range (n + 1 - i), B l)
          (fun i => mul_nonneg (hA i) (Finset.sum_nonneg fun l _ => hB l)) n 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_toSection_add_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (S T : SmoothCcTensor g r s) :
    riemannianFiberNormSq (I := I) (M := M) g r s x ((S + T).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g r s x (S.toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g r s x (T.toSection x) := by
  rw [SmoothCcTensor.toSection_add]
  exact riemannianFiberNormSq_add_le (I := I) (M := M) g r s x _ _

private theorem wOmega_L2_topsep
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ n : ℕ, n ≤ a + 1 →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 n (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
            Ktop * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 + C n := by
  classical
  obtain ⟨Ktop_xi, hKtop_xi_nn, Cxi, hCxi_nn, hxi⟩ :=
    wXi_L2_topsep (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  obtain ⟨ΛClow, hΛClow_nn, hClow⟩ :=
    cometricCastG0_riemannianFiberNormSq_lowOrder_le (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨ΛCsup, FC, hΛCsup_nn, hFC_nn, hCgen⟩ :=
    cometricCastG0_sup_and_jetL2_bound (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨ΛX, FX, hΛX_nn, hFX_nn, hXgen⟩ :=
    connectionDifferenceLoweredVariation_lowOrder_jetL2_succ (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  choose CT hCT_nn hCT using
    (fun q : ℕ => exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 3 0 1 3 q)
  refine ⟨2 * ΛClow 0 * Ktop_xi,
    mul_nonneg (mul_nonneg (by norm_num) (hΛClow_nn 0)) hKtop_xi_nn,
    fun n => 2 * ΛClow 0 * Cxi n +
      2 * ((n : ℝ) * diagonalGridGrowthFactor (E := E) n) *
        (CT n * (ΛX 0 * FC n + ΛCsup ^ 2 * FX n)),
    fun n => add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (hΛClow_nn 0)) (hCxi_nn n))
      (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (Nat.cast_nonneg n) (operatorFieldApplicationGdiag_nonneg (E := E) n)))
        (mul_nonneg (hCT_nn n) (add_nonneg (mul_nonneg (hΛX_nn 0) (hFC_nn n))
          (mul_nonneg (sq_nonneg _) (hFX_nn n))))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball n hn
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  obtain ⟨hCsup, hCsum⟩ := hCgen g₁ P hδ_le hδ htie hPball
  obtain ⟨hXlow, hXsum⟩ := hXgen g₁ P htie hδ_le hδ0 hδ hPball
  have hc0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 1 x
      ((cometricDoubleTraceCast (I := I) g₀ g₁).toSection x) ≤ ΛClow 0 := by
    intro x
    have h := hClow g₁ P htie hδ_le hδ0 hδ hPball 0 (by norm_num) x
    simpa only [CovariantGradient.iteratedCovGrad_zero] using h
  have hX0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
      ((Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤ (Real.sqrt
        (ΛX 0)) ^ 2 := by
    intro x
    rw [Real.sq_sqrt (hΛX_nn 0)]
    have h := hXlow 0 (by norm_num) x
    simpa only [CovariantGradient.iteratedCovGrad_zero] using h
  have hwxi_int : MeasureTheory.Integrable
      (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
          (M := M) g₀ g₁ g_bg)).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 0 (3 + n)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg))
  obtain ⟨htri_int, htri_bd⟩ := hCT n (cometricDoubleTraceCast (I := I) g₀ g₁)
    (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg) ΛCsup (Real.sqrt (ΛX 0)) hΛCsup_nn
      (Real.sqrt_nonneg _)
    hCsup hX0
  have hwform : Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 (cometricDoubleTraceCast (I := I) g₀ g₁)
        (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg) := by
    rw [show Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 1 (cometricDoubleTraceCast (I := I) g₀ g₁)
          (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg) from rfl]
    exact (OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g₀ 3 1 (cometricDoubleTraceCast (I := I) g₀ g₁)
      (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).symm
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 n (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I)
            (M := M) g₀ g₁ g_bg)).toSection x) ≤
        (2 * ΛClow 0) * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
              (M := M) g₀ g₁ g_bg)).toSection x)
          + (2 * ((n : ℝ) * diagonalGridGrowthFactor (E := E) n)) *
            ∑ i ∈ Finset.range (n + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i (cometricDoubleTraceCast
                    (I := I) g₀ g₁)).toSection x)
                * ∑ l ∈ Finset.range (n + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l
                        (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
    intro x
    rw [hwform, iteratedCovGrad_operatorFieldComposition_eq_argCorner_add_lower (I := I) (M := M) g₀ 0 3 1
      (cometricDoubleTraceCast (I := I) g₀ g₁) (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
        (M := M) g₀ g₁ g_bg) n]
    refine le_trans (riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 0 (1 + n) x _ _) ?_
    have hcorner : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + n) x
        ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 (3 + n) (1 + n)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 3 1 (cometricDoubleTraceCast (I := I) g₀ g₁) n n)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n
            (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg))).toSection x) ≤
        ΛClow 0 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
            (M := M) g₀ g₁ g_bg)).toSection x) := by
      refine le_trans (riemannianFiberNormSq_operatorFieldComposition_operatorFieldApplicationLeibnizPsi_diag_le (I := I) (M := M) g₀ 0 3 1
        (cometricDoubleTraceCast (I := I) g₀ g₁) n
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
          (M := M) g₀ g₁ g_bg)) x) ?_
      exact mul_le_mul_of_nonneg_right (hc0 x)
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + n) x _)
    have hlower : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + n) x
        ((∑ k ∈ Finset.range n,
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 (3 + k) (1 + n)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 3 1 (cometricDoubleTraceCast
              (I := I) g₀ g₁) n k)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 k
              (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg))).toSection x) ≤
        ((n : ℝ) * diagonalGridGrowthFactor (E := E) n) *
          ∑ i ∈ Finset.range (n + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i (cometricDoubleTraceCast
                  (I := I) g₀ g₁)).toSection x)
              * ∑ l ∈ Finset.range (n + 1 - i),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l
                      (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).toSection x) := by
      refine le_trans (riemannianFiberNormSq_operatorFieldComposition_argLower_le (I := I) (M := M) g₀ 0 3 1
        (cometricDoubleTraceCast (I := I) g₀ g₁) (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
          (M := M) g₀ g₁ g_bg) n x) ?_
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (Nat.cast_nonneg n) (operatorFieldApplicationGdiag_nonneg (E := E) n))
      exact sum_antidiagonal_mul_le_triangular_sum
        (fun i => riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i
            (cometricDoubleTraceCast (I := I) g₀ g₁)).toSection x))
        (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l
            (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).toSection x))
        (fun i => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 3 (1 + i) x _)
        (fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + l) x _) n
    simpa only [mul_assoc] using
      add_le_add
        (mul_le_mul_of_nonneg_left hcorner (by norm_num : (0 : ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_left hlower (by norm_num : (0 : ℝ) ≤ 2))
  have hbridge := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 0 (1 + n)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 n (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg))
    (fun x => (2 * ΛClow 0) * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
            (M := M) g₀ g₁ g_bg)).toSection x)
        + (2 * ((n : ℝ) * diagonalGridGrowthFactor (E := E) n)) *
          ∑ i ∈ Finset.range (n + 1),
            riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i (cometricDoubleTraceCast
                  (I := I) g₀ g₁)).toSection x)
              * ∑ l ∈ Finset.range (n + 1 - i),
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l
                      (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).toSection x))
    ((hwxi_int.const_mul (2 * ΛClow 0)).add
      (htri_int.const_mul (2 * ((n : ℝ) * diagonalGridGrowthFactor (E := E) n))))
    hpt
  rw [MeasureTheory.integral_add (hwxi_int.const_mul (2 * ΛClow 0))
      (htri_int.const_mul (2 * ((n : ℝ) * diagonalGridGrowthFactor (E := E) n))),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hbridge
  have hwxi_eq : (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
          (M := M) g₀ g₁ g_bg)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
        (M := M) g₀ g₁ g_bg)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def, Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  rw [hwxi_eq] at hbridge
  have hgrid_ballU : (∫ x, (∑ i ∈ Finset.range (n + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i (cometricDoubleTraceCast
              (I := I) g₀ g₁)).toSection x)
          * ∑ l ∈ Finset.range (n + 1 - i),
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l
                  (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).toSection x))
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
      CT n * (ΛX 0 * FC n + ΛCsup ^ 2 * FX n) := by
    refine le_trans htri_bd ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCT_nn n)
    rw [Real.sq_sqrt (hΛX_nn 0)]
    have e1 : ΛX 0 * (∑ i ∈ Finset.range (n + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i (cometricDoubleTraceCast (I := I) g₀ g₁)‖ ^ 2) ≤
        ΛX 0 * FC n := mul_le_mul_of_nonneg_left (hCsum n hn) (hΛX_nn 0)
    have e2 : ΛCsup ^ 2 * (∑ l ∈ Finset.range (n + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
          (M := M) g₀ g₁ g_bg)‖ ^ 2) ≤
        ΛCsup ^ 2 * FX n := mul_le_mul_of_nonneg_left (hXsum n hn) (sq_nonneg ΛCsup)
    exact add_le_add e1 e2
  have htop := hxi g₁ P htie hδ_le hδ0 hδ hPball n hn
  have hc1 : (2 * ΛClow 0) *
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I)
          (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
      2 * ΛClow 0 * Ktop_xi *
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 + 2 * ΛClow 0 * Cxi n := by
    simpa only [mul_add, mul_assoc] using
      mul_le_mul_of_nonneg_left htop
        (mul_nonneg (by norm_num) (hΛClow_nn 0))
  have hc2 : (2 * ((n : ℝ) * diagonalGridGrowthFactor (E := E) n)) *
        (∫ x, (∑ i ∈ Finset.range (n + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 (1 + i) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i (cometricDoubleTraceCast
                (I := I) g₀ g₁)).toSection x)
            * ∑ l ∈ Finset.range (n + 1 - i),
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l
                    (Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCcDiff (I := I) (M := M) g₀ g₁ g_bg)).toSection x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
      2 * ((n : ℝ) * diagonalGridGrowthFactor (E := E) n) * (CT n *
        (ΛX 0 * FC n + ΛCsup ^ 2 * FX n)) := by
    exact mul_le_mul_of_nonneg_left hgrid_ballU
      (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg n) (operatorFieldApplicationGdiag_nonneg (E := E) n)))
  exact hbridge.trans ((add_le_add hc1 hc2).trans_eq (add_assoc _ _ _))

private theorem wAlpha_L2_topsep
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ i : ℕ, i ≤ a →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I)
            (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
            Ktop * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 + C i := by
  classical
  obtain ⟨Ktop_om, hKtop_om_nn, Com, hCom_nn, hom⟩ :=
    wOmega_L2_topsep (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  obtain ⟨ΛO, FO, hΛO_nn, hFO_nn, hOgen⟩ :=
    connectionDifferenceVariationTrace_lowOrder_jetL2_succ (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  obtain ⟨ΛCd, FCd, hΛCd_nn, hFCd_nn, hCdgen⟩ :=
    connectionDifferenceSection_lowOrder_jetL2_succ (I := I) (M := M) g₀ a ha_super hR hδ₀
  have hTA_ex : ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g₀ 1 2) (T : SmoothCcTensor g₀ 0 1)
        (ΛS' ΛT' : ℝ), 0 ≤ ΛS' → 0 ≤ ΛT' →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (S.toSection x) ≤ ΛS' ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 1 x (T.toSection x) ≤ ΛT' ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ i ∈ Finset.range (q + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i S).toSection x)
                * ∑ l ∈ Finset.range (q + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ i ∈ Finset.range (q + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i S).toSection x)
                * ∑ l ∈ Finset.range (q + 1 - i),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + l) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            C * (ΛT' ^ 2 * ∑ i ∈ Finset.range (q + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i S‖ ^ 2
                + ΛS' ^ 2 * ∑ l ∈ Finset.range (q + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 l T‖ ^ 2) := by
    intro q
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 1 0 2 1 q
    exact ⟨C, hC_nn, fun S T ΛS' ΛT' h1 h2 h3 h4 => hC S T ΛS' ΛT' h1 h2 h3 h4⟩
  choose CT hCT_nn hCT using hTA_ex
  refine ⟨2 * Ktop_om, mul_nonneg (by norm_num) hKtop_om_nn,
    fun i => 2 * Com (i + 1) +
      2 * (diagonalGridGrowthFactor (E := E) i * (CT i * (ΛO 0 * FCd i + ΛCd 0 * FO i))),
    fun i => add_nonneg (mul_nonneg (by norm_num) (hCom_nn (i + 1)))
      (mul_nonneg (by norm_num) (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
        (mul_nonneg (hCT_nn i) (add_nonneg (mul_nonneg (hΛO_nn 0) (hFCd_nn i))
          (mul_nonneg (hΛCd_nn 0) (hFO_nn i)))))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball i hi
  obtain ⟨hOlow, hOsum⟩ := hOgen g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hCdlow, hCdsum⟩ := hCdgen g₁ P htie hδ_le hδ0 hδ hPball
  have hwCAlow : ∀ n : ℕ, n ≤ 1 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I)
          (M := M) g₀ g₁)).toSection x) ≤
      ΛCd n := by
    intro n hn x
    rw [riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceRaisedSlot0_eq_connectionDifferenceSection (I := I)
      (M := M) g₀ g₁ n x]
    exact hCdlow n hn x
  have hwCAsum : ∀ i : ℕ, i ≤ a + 1 →
      ∑ q ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 q (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I)
          (M := M) g₀ g₁)‖ ^ 2 ≤ FCd i := by
    intro i hi
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun q _ => ?_))) (hCdsum i hi)
    rw [norm_iteratedCovGrad_connectionDifferenceRaisedEndomorphism_eq_connectionDifferenceSection (I := I) (M := M) g₀ g₁ q]
  have hBform : Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I) (M := M) g₀ g₁ g_bg =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 2 (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)
        (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg) := rfl
  have hBi : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I)
    (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
      diagonalGridGrowthFactor (E := E) i * (CT i * (ΛO 0 * FCd i + ΛCd 0 * FO i)) := by
    have hO0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 1 x
        ((Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤ (Real.sqrt (ΛO 0)) ^ 2 := by
      intro x
      rw [Real.sq_sqrt (hΛO_nn 0)]
      have h := hOlow 0 (by omega) x
      simpa only [CovariantGradient.iteratedCovGrad_zero] using h
    have hCA0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
        ((Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁).toSection x) ≤ (Real.sqrt
          (ΛCd 0)) ^ 2 := by
      intro x
      rw [Real.sq_sqrt (hΛCd_nn 0)]
      have h := hwCAlow 0 (by omega) x
      simpa only [CovariantGradient.iteratedCovGrad_zero] using h
    obtain ⟨hgrid_int, hgrid_bound⟩ := hCT i (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)
      (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg) (Real.sqrt (ΛCd 0)) (Real.sqrt (ΛO 0))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hCA0 hO0
    rw [hBform]
    have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀
      0 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 2 (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I)
          (M := M) g₀ g₁)
          (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)))
      (fun x => diagonalGridGrowthFactor (E := E) i *
        ∑ n ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I)
                (M := M) g₀ g₁)).toSection x)
            * ∑ l ∈ Finset.range (i + 1 - n),
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (1 + l) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 l
                    (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)).toSection x))
      (hgrid_int.const_mul (diagonalGridGrowthFactor (E := E) i))
      (fun x => DifferentialGeometry.Analysis.Spectral.operatorFieldApplication_iteratedCovGrad_diagonalProductGrid_le (I := I)
        (M := M) g₀ 1 2
        (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁) (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I)
          (M := M) g₀ g₁ g_bg) i x)
    refine le_trans hkey ?_
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) i)
    refine le_trans hgrid_bound ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCT_nn i)
    rw [Real.sq_sqrt (hΛO_nn 0), Real.sq_sqrt (hΛCd_nn 0)]
    have e1 : ΛO 0 * (∑ n ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (Parabolic.DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
        ΛO 0 * FCd i := mul_le_mul_of_nonneg_left (hwCAsum i (by omega)) (hΛO_nn 0)
    have e2 : ΛCd 0 * (∑ l ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 l (Parabolic.DeTurckRicci.VectorField.deTurckVFFlat (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2) ≤
        ΛCd 0 * FO i := mul_le_mul_of_nonneg_left (hOsum i (by omega)) (hΛCd_nn 0)
    linarith [e1, e2]
  have hAi : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I)
    (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
      Ktop_om * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P‖ ^ 2 + Com (i + 1) := by
    rw [deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm_iteratedCovGrad_norm_eq_succ (I := I) (M := M) g₀ g₁ g_bg i]
    exact hom g₁ P htie hδ_le hδ0 hδ hPball (i + 1) (by omega)
  have htri : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I)
    (M := M) g₀ g₁ g_bg)‖ ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I)
        (M := M) g₀ g₁ g_bg)‖ +
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I)
          (M := M) g₀ g₁ g_bg)‖ := by
    rw [Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin, iteratedCovGrad_add]
    exact norm_add_le _ _
  nlinarith only [htri, hAi, hBi,
    norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I)
      (M := M) g₀ g₁ g_bg)),
    norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I)
      (M := M) g₀ g₁ g_bg)),
    norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilin (I := I)
      (M := M) g₀ g₁ g_bg)),
    sq_nonneg (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinCovGradTerm (I := I)
      (M := M) g₀ g₁ g_bg)‖ -
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismBilinConnectionDifferenceTerm (I := I)
        (M := M) g₀ g₁ g_bg)‖)]
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem
    Icc_subset_metricPerturbationPathDomain) in
theorem deTurckVectorFieldCovariantDerivativeEndomorphismInsert_path_iteratedCovGrad_norm_sq_top_order_bound
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (i : ℕ), i ≤ a →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2 ≤
            Ktop * (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) +
            Kc i * (1 + ∑ j ∈ Finset.range (i + 3),
              (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨Ktop_a, hKtop_a_nn, C_a, hC_a_nn, ha⟩ :=
    wAlpha_L2_topsep (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  refine ⟨Ktop_a, hKtop_a_nn, C_a, hC_a_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball s hs i hi
  have hsum_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 3),
      (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
    add_nonneg zero_le_one
      (Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases hMne : Nonempty M
  · obtain ⟨x₀⟩ := hMne
    have hs0 : (0 : ℝ) ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have h1ms : (0 : ℝ) ≤ 1 - s := sub_nonneg.mpr hs1
    have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
    have hδ'_lt : δ' < 1 := lt_of_le_of_lt hδ'_le hδ₀
    have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
        (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s))
        ((1 - s) * δ' + s * δ) :=
      convexPerturbation_gFibreOpBound (I := I) (M := M) g₀ T T' hδ hδ' hs0 hs1
    have hδP_le : (1 - s) * δ' + s * δ ≤ δ₀ := by
      calc (1 - s) * δ' + s * δ
          ≤ (1 - s) * δ₀ + s * δ₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hδ'_le h1ms)
              (mul_le_mul_of_nonneg_left hδ_le hs0)
        _ = δ₀ := by ring
    have htie : ∀ (y : M) (v w : TangentSpace I y),
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner y v w =
          g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) y v w :=
      fun y v w =>
        metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ'
          (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs) y v w
    have hPball : ∀ j : ℕ, j ≤ a + 2 →
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
      intro j hj
      have heq : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
          = (1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
        rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
          iteratedCovGrad_add, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
      rw [heq]
      calc ‖(1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
              + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
          ≤ ‖(1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + ‖s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
        _ = (1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
              + s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg h1ms, abs_of_nonneg hs0]
        _ ≤ (1 - s) * R + s * R :=
            add_le_add (mul_le_mul_of_nonneg_left (hT'ball j hj) h1ms)
              (mul_le_mul_of_nonneg_left (hTball j hj) hs0)
        _ = R := by ring
    have hwin : ∀ j : ℕ,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 := by
      intro j
      have heq : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)
          = (1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
            + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T := by
        rw [show convexPerturbation (I := I) g₀ T T' s = (1 - s) • T' + s • T from rfl,
          iteratedCovGrad_add, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
      have hnorm_le : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T T' s)‖ ≤
          (1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
            + s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
        rw [heq]
        calc ‖(1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'
                + s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖
            ≤ ‖(1 - s) • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
                + ‖s • CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := norm_add_le _ _
          _ = (1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖
                + s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg h1ms, abs_of_nonneg hs0]
      calc ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2
          ≤ ((1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ +
              s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = (1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 +
              s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 -
              s * (1 - s) * (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ -
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖) ^ 2 := by ring
        _ ≤ (1 - s) * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 +
              s * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 :=
            sub_le_self _ (mul_nonneg (mul_nonneg hs0 h1ms) (sq_nonneg _))
        _ ≤ 1 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 +
              1 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right (sub_le_self 1 hs0) (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hs1 (sq_nonneg _))
        _ = ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2 := by
            rw [one_mul, one_mul, add_comm]
    have hδP0 : 0 ≤ (1 - s) * δ' + s * δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδP x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀
          (convexPerturbation (I := I) g₀ T T' s) x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : (1 - s) * δ' + s * δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : ((1 - s) * δ' + s * δ) * Real.sqrt (g₀.inner x₀ v v) *
          Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : ((1 - s) * δ' + s * δ) * Real.sqrt (g₀.inner x₀ v v) < 0 :=
          mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      exact (not_lt_of_ge (le_trans habs_nn hbound)) hrhs_neg
    rw [deTurckVectorFieldCovariantDerivativeEndomorphismInsert_iteratedCovGrad_norm_eq_bilin (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg i]
    have hbase := ha (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball i hi
    have htop_le : Ktop_a *
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2)
            (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
        Ktop_a * (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hwin (i + 2)) hKtop_a_nn
    have hrem_le : C_a i ≤ C_a i * (1 + ∑ j ∈ Finset.range (i + 3),
        (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
      calc C_a i = C_a i * 1 := (mul_one _).symm
        _ ≤ C_a i * (1 + ∑ j ∈ Finset.range (i + 3),
              (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ =>
                add_nonneg (sq_nonneg _) (sq_nonneg _)))) (hC_a_nn i)
    exact hbase.trans (add_le_add htop_le hrem_le)
  · have hem : IsEmpty M := not_nonempty_iff.mp hMne
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    rw [hz]
    have hrhs : (0 : ℝ) ≤ Ktop_a * (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T‖ ^ 2 +
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) T'‖ ^ 2) +
        C_a i * (1 + ∑ j ∈ Finset.range (i + 3),
          (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) :=
      add_nonneg (mul_nonneg hKtop_a_nn (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_nonneg (hC_a_nn i) hsum_nn)
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hrhs

theorem deTurckVectorFieldCovariantDerivativeEndomorphismInsert_path_covariantJetNormSq_top_order_bound
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∑ i ∈ Finset.range (a + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
                (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2 ≤
            Ktop * (∑ j ∈ Finset.range (a + 3),
                (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) +
            Kc * (1 + ∑ j ∈ Finset.range (a + 3),
                (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  obtain ⟨Ktop, hKtop_nn, Kc, hKc_nn, hper⟩ :=
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert_path_iteratedCovGrad_norm_sq_top_order_bound
      (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  refine ⟨Ktop, hKtop_nn, ∑ i ∈ Finset.range (a + 1), Kc i,
    Finset.sum_nonneg (fun i _ => hKc_nn i), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball s hs
  exact jetL2_sum_lowShift a 2 3 Ktop hKtop_nn Kc hKc_nn
    (fun i => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
      (Parabolic.DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2)
    (fun j => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)
    (fun j => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun i hi => hper T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs i hi)

end DeTurckLieCovariantDerivativeInsertionTopOrder

end DifferentialGeometry.Analysis.Sobolev

end
