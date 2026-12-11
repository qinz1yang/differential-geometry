module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.FirstOrderTermJetBounds
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.EmptyNorm
import all DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.CorrectionFields

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature (chartRiemannTensor)
open DifferentialGeometry.Geometry.Operator
  (extChartAt_target_subset_interior_of_boundaryless)
open DifferentialGeometry.Geometry.Connection.CovariantGradient (covGrad)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel (unitModel unitTensor)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck (smoothCcTensor_ext_of_unitModel domDomCongrSection riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric (pathIntegralCoeffField pathIntegralCoeffField_operatorFieldApplication_eq pathIntegralCoeffField_toSection)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition (linearizedRicciCovariantJetJointSmoothness linearizedRicciCovariantJetJointSmoothness_zero linearizedRicciSecondOrderFieldLichnerowicz linearizedRicciOrderZeroBaseCoeff linearizedRicciFirstOrderBaseCoeff traceHessianCoeff ricciFirstOrderKoszulCoeff unitModel_eq_ccTensorBilin_local)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField (linearizedRicciCovariantJetJointContinuity exists_linearizedRicciOrder1DivCoeff ricciTensor_realize_sub_eq_covariantJet_operatorFieldApply linearizedRicciOrderZeroField linearizedRicciFirstOrderField linearizedRicciOrderZeroCorrectionField linearizedRicciFirstOrderCorrectionField linearizedRicci_orderZeroField_jointSmooth linearizedRicci_firstOrderField_jointSmooth linearizedRicci_secondOrderFieldLichnerowicz_jointSmooth exists_firstOrderKoszul_metricPerturbationPath_riemannianFiberNormSq_ballUniform continuousBilinearMap_basis_expand unitModel_basis_expand_two)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (ricciDeTurckPrincipalCoefficient ccTensor02Symm ccTensor02Symm_sub smoothCcTensorBilinForm_ccTensor02Symm iteratedCovGrad_ccTensor02Symm_eq)
open DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral (operatorFieldApplication_zero_left)

open DifferentialGeometry.Geometry.Metric.DeTurck (deTurckVF)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (metricPerturbationPathDomain metricPerturbationPathDomain_isOpen Icc_subset_metricPerturbationPathDomain linearizedRicciAt
  ricciTensor_realized_sub_eq_integral_linearizedRicci linearizedRicciAt_eq_deriv_chartSum_on_Ioo
  realizedRicciChartSum
  hasDerivAt_realizedRicciChartSum metricPerturbationPath)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (symmAbsorbedCoeff symmAbsorbedCoeff_operatorFieldApplication_eq)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck (exists_iteratedCovGrad_unitModel_domDomCongrSection)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation (symmAbsorbedCoeff_riemannianFiberNormSq_le symmAbsorbedCoeff_jet_le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_tame : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace (cometricLmodel)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (lieDeTurckChartSlope deriv_metricPerturbationPath_chartLieDeTurckComp_eq_chartSlope)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie (deTurckLieSecondOrderPrincipalCoeff deTurckLieFirstOrderCoeff deTurckLieSecondOrderPrincipalCoeff_metricPerturbationPath_jointSmooth)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (deTurckLieCoeffField)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck (deTurckLieFirstOrderCoeff_metricPerturbationPath_jointSmooth deTurckLieCoeffField_metricPerturbationPath_jointSmooth)
open DifferentialGeometry.Geometry.Operator.Tensor (reindexCoefficientInputSlots reindexCoefficientInputSlotsFiber reindexCoefficientInputSlotsFiber_apply reindexCoefficientInputSlots_toSection)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie (deTurckLieTraceCoeff deTurckLieTraceCoeff_toSection deTurckLieTraceFib domDomCongrFibPerm_apply deTurckLieSecondOrderDivSlotPermA deTurckLieSecondOrderDivSlotPermATranspose)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition (traceHessianFib domDomCongrFib_apply traceHessianSlotPerm traceHessianCoeff_toSection)





open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (convexPerturbation convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem)

private theorem lieFirstOrderPiece_connectionDifference_metricPerturbationPath_allOrder_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
              (DifferentialGeometry.Analysis.Sobolev.deTurckLieTraceCoeffPiece (I := I) (M := M)
                g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
                (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I)
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀))‖ ^ 2 ≤
            P i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨Λcom, hΛcom_nn, hLich⟩ :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.exists_lichnerowicz_cometric_metricPerturbationPath_riemannianFiberNormSq_ballUniform
      (I := I) (M := M) g₀ a (R := R) hδ₀
  obtain ⟨Qth, hQth_nn, hQth⟩ :=
    traceHessianCoeff_jetL2_sum_le_of_uniform_jet_bound (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Fcd, hFcd_nn, hFcd⟩ :=
    connectionDifferenceSection_jetL2_le_of_uniform_jet_bound (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Λcd, Fcd0, hΛcd_nn, hFcd0_nn, hcd⟩ :=
    lieFirstOrder_connectionDifference_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
  have h2A : ∀ k : ℕ, ∃ c : ℝ, 0 ≤ c ∧
      ∀ (S : SmoothCcTensor g₀ 4 2) (T : SmoothCcTensor g₀ 3 4)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x (T.toSection x) ≤ ΛT ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            c * (ΛT ^ 2 * ∑ n ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S‖ ^ 2
                + ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T‖ ^ 2) := by
    intro k
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 4 3 2 4 k
    exact ⟨C, hC_nn, fun S T ΛS ΛT h1 h2 h3 h4 => hC S T ΛS ΛT h1 h2 h3 h4⟩
  choose C2 hC2_nn hC2 using h2A
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      (C2 i * ((fr ^ 2 * Λcd) * (2 * Qth i)
        + Λcom * (fr ^ 2 * (2 * ∑ l ∈ Finset.range (i + 1), Fcd l)))), ?_, ?_⟩
  · intro i
    have h1 : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1), Fcd l :=
      Finset.sum_nonneg fun l _ => hFcd_nn l
    have h2 := hQth_nn i
    have h3 := hC2_nn i
    have h4 := operatorFieldApplicationGdiag_nonneg (E := E) i
    positivity
  · intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ i s hs
    set W : ℝ := 1 + ∑ j ∈ Finset.range (i + 2),
      (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) with hW_def
    have hW1 : (1 : ℝ) ≤ W := by
      rw [hW_def]
      have : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
          (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hW_nn : (0 : ℝ) ≤ W := le_trans zero_le_one hW1
    by_cases hM : Nonempty M
    · have := hM
      obtain ⟨htie, hδP, hδP_le⟩ :=
        lieFirstOrder_metricPerturbationPath_pack (I := I) (M := M) g₀ hδ₀ T T' hδ_le hδ hδ'_le hδ' hs
      have hδP0 : (0 : ℝ) ≤ (1 - s) * δ' + s * δ :=
        lieFirstOrder_gFibreOpBound_nonneg (I := I) (M := M) g₀ _ hδP
      have hPball := lieFirstOrder_convexPerturbation_ball (I := I) (M := M) g₀ T T' a
        hTball hT'ball hs
      have hs0 : (0 : ℝ) ≤ s := hs.1
      have h1ms : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
      have hPq : ∀ q : ℕ,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
            2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) := by
        intro q
        have heq := tsmConvex_jet_eq (I := I) (M := M) g₀ T T' s q
        have hle : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
            (convexPerturbation (I := I) g₀ T T' s)‖ ≤
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ := by
          rw [heq]
          calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'
                  + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖
              ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖
                  + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ := norm_add_le _ _
            _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖
                  + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg h1ms, abs_of_nonneg hs0]
            _ ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ +
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ := by
                have hnT := norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T)
                have hnT' := norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T')
                nlinarith
        have hnn : (0 : ℝ) ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
            (convexPerturbation (I := I) g₀ T T' s)‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ -
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖)]
      have hPwin : ∀ w : ℕ, w ≤ i + 2 →
          (1 + ∑ q ∈ Finset.range w,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
              (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤ 2 * W := by
        intro w hw
        have hsum : ∑ q ∈ Finset.range w,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
              (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
            ∑ q ∈ Finset.range w,
              2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) :=
          Finset.sum_le_sum fun q _ => hPq q
        have hmono : ∑ q ∈ Finset.range w,
            2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) ≤
            ∑ q ∈ Finset.range (i + 2),
              2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (finset_range_subset_range_of_le hw)
            (fun _ _ _ => by positivity)
        have hexp : ∑ q ∈ Finset.range (i + 2),
            2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) =
            2 * ∑ q ∈ Finset.range (i + 2),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) := by
          rw [Finset.mul_sum]
        rw [hW_def]
        rw [hexp] at hmono
        linarith [hsum, hmono]
      obtain ⟨hcd0, _⟩ := hcd (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball
      have hS0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((deTurckLieTraceCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ').toSection x) ≤
          (Real.sqrt Λcom) ^ 2 := by
        intro x
        rw [Real.sq_sqrt hΛcom_nn, lieFirstOrder_riemannianFiberNormSq_deTurckLieTraceCoeff_toSection_eq]
        exact (hLich T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x).2
      have hT0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
              g₀))).toSection x) ≤
          (Real.sqrt (fr ^ 2 * Λcd)) ^ 2 := by
        intro x
        rw [Real.sq_sqrt (mul_nonneg (by positivity) hΛcd_nn)]
        refine le_trans (lieFirstOrder_riemannianFiberNormSq_sE2_zero_le (I := I) (M := M) g₀ _ x) ?_
        rw [hfr_def]
        exact mul_le_mul_of_nonneg_left (hcd0 x) (by positivity)
      have hFS : ∑ n ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (deTurckLieTraceCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ')‖ ^ 2 ≤
          (2 * Qth i) * W := by
        have heq : ∑ n ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
              (deTurckLieTraceCoeff (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ')‖ ^ 2 =
            ∑ n ∈ Finset.range (i + 1),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
                (traceHessianCoeff (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 :=
          Finset.sum_congr rfl fun n _ => lieFirstOrder_normSq_iteratedCovGrad_deTurckLieTraceCoeff_eq (I := I) (M := M)
            g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' n
        rw [heq]
        refine le_trans (hQth (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball i) ?_
        have hwin := hPwin (i + 1) (by omega)
        have := hQth_nn i
        nlinarith
      have hFT : ∑ l ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)))‖ ^ 2 ≤
          fr ^ 2 * ((2 * ∑ l ∈ Finset.range (i + 1), Fcd l) * W) := by
        have hstep : ∀ l ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
                (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
                  g₀)))‖ ^ 2 ≤
            fr ^ 2 * (Fcd l * (2 * W)) := by
          intro l hl
          refine le_trans (lieFirstOrder_normSq_iteratedCovGrad_sE2_le (I := I) (M := M) g₀ _ l) ?_
          rw [hfr_def]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine le_trans (hFcd (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball l) ?_
          have hl2 : l + 2 ≤ i + 2 := by
            have := Finset.mem_range.mp hl; omega
          have hwin := hPwin (l + 2) hl2
          have := hFcd_nn l
          nlinarith
        refine le_trans (Finset.sum_le_sum hstep) ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        have : (∑ l ∈ Finset.range (i + 1), Fcd l) * (2 * W) =
            (2 * ∑ l ∈ Finset.range (i + 1), Fcd l) * W := by ring
        rw [this]
      have hmaster := lieFirstOrder_piece_normSq_le (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀) i
        (C2 i) (Real.sqrt Λcom) (Real.sqrt (fr ^ 2 * Λcd))
        ((2 * Qth i) * W) (fr ^ 2 * ((2 * ∑ l ∈ Finset.range (i + 1), Fcd l) * W))
        (hC2_nn i) hFS hFT
        (hC2 i _ _ (Real.sqrt Λcom) (Real.sqrt (fr ^ 2 * Λcd))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hS0 hT0)
      refine le_trans hmaster (le_of_eq ?_)
      rw [Real.sq_sqrt hΛcom_nn, Real.sq_sqrt (mul_nonneg (by positivity) hΛcd_nn)]
      dsimp only
      ring
    · have hIsE := not_nonempty_iff.mp hM
      have h0 := SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) (hM := hIsE) g₀ 3 (2 + i)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ'
            ρ
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)))
      rw [h0]
      have hP_nn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i *
          (C2 i * ((fr ^ 2 * Λcd) * (2 * Qth i)
            + Λcom * (fr ^ 2 * (2 * ∑ l ∈ Finset.range (i + 1), Fcd l)))) := by
        have h1 : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1), Fcd l :=
          Finset.sum_nonneg fun l _ => hFcd_nn l
        have h2 := hQth_nn i
        have h3 := hC2_nn i
        have h4 := operatorFieldApplicationGdiag_nonneg (E := E) i
        positivity
      dsimp only
      nlinarith

private theorem lieFirstOrderPiece_connectionDifferenceBackground_metricPerturbationPath_allOrder_tameEnvelope
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
              (DifferentialGeometry.Analysis.Sobolev.deTurckLieTraceCoeffPiece (I := I) (M := M)
                g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
                (DifferentialGeometry.Analysis.Sobolev.deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M)
                  g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg))‖ ^ 2 ≤
            P i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  have hconvex_bound : ∀ (x y s : ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ x → 0 ≤ y →
      (1 - s) * y + s * x ≤ x + y := by
    intro x y s hs0 hs1 hx hy
    nlinarith only [hs0, hs1, hx, hy]
  have hnorm_square_bound : ∀ (x y z : ℝ), 0 ≤ x → x ≤ y + z →
      x ^ 2 ≤ 2 * (y ^ 2 + z ^ 2) := by
    intro x y z hx hle
    nlinarith only [hx, hle, sq_nonneg (y - z)]
  have hwindow_bound : ∀ (x y z : ℝ), x ≤ y → y ≤ 2 * z →
      1 + x ≤ 2 * (1 + z) := by
    intro x y z hxy hyz
    linarith only [hxy, hyz]
  have hbackground_bound : ∀ (u v b f w : ℝ), u ≤ 2 * v + 2 * b →
      v ≤ f * (2 * w) → 0 ≤ b → 1 ≤ w → u ≤ (4 * f + 2 * b) * w := by
    intro u v b f w hu hv hb hw
    nlinarith only [hu, hv, hb, hw]
  have hcoefficient_nonneg : ∀ (d c f k q l z : ℝ),
      0 ≤ d → 0 ≤ c → 0 ≤ k → 0 ≤ q → 0 ≤ l → 0 ≤ z →
      0 ≤ d * (c * ((f ^ 2 * k) * q + l * (f ^ 2 * z))) := by
    intro d c f k q l z hd hc hk hq hl hz
    exact mul_nonneg hd (mul_nonneg hc
      (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg f) hk) hq)
        (mul_nonneg hl (mul_nonneg (sq_nonneg f) hz))))
  have hfactor : ∀ (d c f k q l z w : ℝ),
      d * (c * ((f ^ 2 * k) * (q * w) + l * (f ^ 2 * (z * w)))) =
        (d * (c * ((f ^ 2 * k) * q + l * (f ^ 2 * z)))) * w := by
    intro d c f k q l z w
    ring
  obtain ⟨Λcom, hΛcom_nn, hLich⟩ :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.exists_lichnerowicz_cometric_metricPerturbationPath_riemannianFiberNormSq_ballUniform
      (I := I) (M := M) g₀ a (R := R) hδ₀
  obtain ⟨Qth, hQth_nn, hQth⟩ :=
    traceHessianCoeff_jetL2_sum_le_of_uniform_jet_bound (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Fcd, hFcd_nn, hFcd⟩ :=
    connectionDifferenceSection_jetL2_le_of_uniform_jet_bound (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Λcd, Fcd0, hΛcd_nn, hFcd0_nn, hcd⟩ :=
    lieFirstOrder_connectionDifference_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Λfx, hΛfx_nn, hΛfx⟩ :=
    Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 1 2
      (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)
  have h2A : ∀ k : ℕ, ∃ c : ℝ, 0 ≤ c ∧
      ∀ (S : SmoothCcTensor g₀ 4 2) (T : SmoothCcTensor g₀ 3 4)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x (T.toSection x) ≤ ΛT ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            c * (ΛT ^ 2 * ∑ n ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S‖ ^ 2
                + ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T‖ ^ 2) := by
    intro k
    exact exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g₀ 4 3 2 4 k
  choose C2 hC2_nn hC2 using h2A
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      (C2 i * ((fr ^ 2 * (2 * Λcd + 2 * Λfx)) * (2 * Qth i)
        + Λcom * (fr ^ 2 * (∑ l ∈ Finset.range (i + 1), (4 * Fcd l
            + 2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
                (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2))))), ?_, ?_⟩
  · intro i
    have h1 : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1), (4 * Fcd l
        + 2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
            (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2) :=
      Finset.sum_nonneg fun l _ =>
        add_nonneg (mul_nonneg (by norm_num) (hFcd_nn l))
          (mul_nonneg (by norm_num) (sq_nonneg _))
    have h2 := hQth_nn i
    have h3 := hC2_nn i
    have h4 := operatorFieldApplicationGdiag_nonneg (E := E) i
    have h5 : (0 : ℝ) ≤ 2 * Λcd + 2 * Λfx := by linarith only [hΛcd_nn, hΛfx_nn]
    exact hcoefficient_nonneg _ _ _ _ _ _ _ h4 h3 h5
      (mul_nonneg (by norm_num) h2) hΛcom_nn h1
  · intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ i s hs
    let gP : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
    let TP : SmoothCcTensor g₀ 0 2 := convexPerturbation (I := I) g₀ T T' s
    set W : ℝ := 1 + ∑ j ∈ Finset.range (i + 2),
      (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) with hW_def
    have hW1 : (1 : ℝ) ≤ W := by
      rw [hW_def]
      have : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
          (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      exact le_add_of_nonneg_right this
    have hW_nn : (0 : ℝ) ≤ W := le_trans zero_le_one hW1
    by_cases hM : Nonempty M
    · have := hM
      obtain ⟨htie, hδP, hδP_le⟩ :=
        lieFirstOrder_metricPerturbationPath_pack (I := I) (M := M) g₀ hδ₀ T T' hδ_le hδ hδ'_le hδ' hs
      have hδP0 : (0 : ℝ) ≤ (1 - s) * δ' + s * δ :=
        lieFirstOrder_gFibreOpBound_nonneg (I := I) (M := M) g₀ _ hδP
      have hPball := lieFirstOrder_convexPerturbation_ball (I := I) (M := M) g₀ T T' a
        hTball hT'ball hs
      have hs0 : (0 : ℝ) ≤ s := hs.1
      have h1ms : (0 : ℝ) ≤ 1 - s := by exact sub_nonneg.mpr hs.2
      have hPq : ∀ q : ℕ,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q TP‖ ^ 2 ≤
            2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) := by
        intro q
        have heq := tsmConvex_jet_eq (I := I) (M := M) g₀ T T' s q
        have hle : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
            TP‖ ≤
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ := by
          rw [heq]
          calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'
                  + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖
              ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖
                  + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ := norm_add_le _ _
            _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖
                  + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg h1ms, abs_of_nonneg hs0]
            _ ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ +
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ := by
                have hnT := norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T)
                have hnT' := norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T')
                exact hconvex_bound _ _ s hs0 hs.2 hnT hnT'
        have hnn : (0 : ℝ) ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
            TP‖ := norm_nonneg _
        exact hnorm_square_bound _ _ _ hnn hle
      have hPwin : ∀ w : ℕ, w ≤ i + 2 →
          (1 + ∑ q ∈ Finset.range w,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
              TP‖ ^ 2) ≤ 2 * W := by
        intro w hw
        have hsum : ∑ q ∈ Finset.range w,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
              TP‖ ^ 2 ≤
            ∑ q ∈ Finset.range w,
              2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) :=
          Finset.sum_le_sum fun q _ => hPq q
        have hmono : ∑ q ∈ Finset.range w,
            2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) ≤
            ∑ q ∈ Finset.range (i + 2),
              2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (finset_range_subset_range_of_le hw)
            (fun _ _ _ => by positivity)
        have hexp : ∑ q ∈ Finset.range (i + 2),
            2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) =
            2 * ∑ q ∈ Finset.range (i + 2),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) := by
          rw [Finset.mul_sum]
        rw [hW_def]
        rw [hexp] at hmono
        exact hwindow_bound _ _ _ hsum hmono
      obtain ⟨hcd0, _⟩ := hcd gP
        TP htie hδP_le hδP0 hδP hPball
      have hΨ0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
            gP g_bg).toSection x) ≤
          2 * Λcd + 2 * Λfx := by
        intro x
        rw [lieFirstOrder_connectionDifferenceBackground_decomp (I := I) (M := M) g₀
          gP g_bg]
        refine le_trans (riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 1 2 _ _ x) ?_
        have h1 := hcd0 x
        have h2 := hΛfx x
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left h2 (by norm_num))
      have hΨ0_nn : (0 : ℝ) ≤ 2 * Λcd + 2 * Λfx := by linarith only [hΛcd_nn, hΛfx_nn]
      have hS0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((deTurckLieTraceCoeff (I := I) (M := M) g₀
            gP σ').toSection x) ≤
          (Real.sqrt Λcom) ^ 2 := by
        intro x
        rw [Real.sq_sqrt hΛcom_nn, lieFirstOrder_riemannianFiberNormSq_deTurckLieTraceCoeff_toSection_eq]
        exact (hLich T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x).2
      have hT0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
            (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
              gP g_bg))).toSection x) ≤
          (Real.sqrt (fr ^ 2 * (2 * Λcd + 2 * Λfx))) ^ 2 := by
        intro x
        rw [Real.sq_sqrt (mul_nonneg (by positivity) hΨ0_nn)]
        refine le_trans (lieFirstOrder_riemannianFiberNormSq_sE2_zero_le (I := I) (M := M) g₀ _ x) ?_
        rw [hfr_def]
        exact mul_le_mul_of_nonneg_left (hΨ0 x) (by positivity)
      have hFS : ∑ n ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (deTurckLieTraceCoeff (I := I) (M := M) g₀
              gP σ')‖ ^ 2 ≤
          (2 * Qth i) * W := by
        have heq : ∑ n ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
              (deTurckLieTraceCoeff (I := I) (M := M) g₀
                gP σ')‖ ^ 2 =
            ∑ n ∈ Finset.range (i + 1),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
                (traceHessianCoeff (I := I) (M := M) g₀
                  gP)‖ ^ 2 :=
          Finset.sum_congr rfl fun n _ => lieFirstOrder_normSq_iteratedCovGrad_deTurckLieTraceCoeff_eq (I := I) (M := M)
            g₀ gP σ' n
        rw [heq]
        refine le_trans (hQth gP
          TP htie hδP_le hδP0 hδP hPball i) ?_
        have hwin := hPwin (i + 1) (by omega)
        have := hQth_nn i
        calc
          _ ≤ Qth i * (2 * W) := mul_le_mul_of_nonneg_left hwin (hQth_nn i)
          _ = _ := by rw [← mul_assoc, mul_comm (Qth i) 2]
      have hFT : ∑ l ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
              (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
                gP g_bg)))‖ ^ 2 ≤
          fr ^ 2 * ((∑ l ∈ Finset.range (i + 1), (4 * Fcd l
            + 2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
                (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2)) * W) := by
        have hstep : ∀ l ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
                (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
                  gP g_bg)))‖ ^ 2 ≤
            fr ^ 2 * ((4 * Fcd l
              + 2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
                  (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2) * W) := by
          intro l hl
          refine le_trans (lieFirstOrder_normSq_iteratedCovGrad_sE2_le (I := I) (M := M) g₀ _ l) ?_
          rw [hfr_def]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hdecomp : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
              (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
                gP g_bg)‖ ^ 2 ≤
              2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
                  (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I)
                    gP g₀)‖ ^ 2
                + 2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
                  (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2 := by
            rw [lieFirstOrder_connectionDifferenceBackground_decomp (I := I) (M := M) g₀
              gP g_bg]
            exact lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 1 2 l _ _
          have hcdl : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I)
                gP g₀)‖ ^ 2 ≤
              Fcd l * (2 * W) := by
            refine le_trans (hFcd gP
              TP htie hδP_le hδP0 hδP hPball l) ?_
            have hl2 : l + 2 ≤ i + 2 := by
              have := Finset.mem_range.mp hl; omega
            have hwin := hPwin (l + 2) hl2
            have := hFcd_nn l
            exact mul_le_mul_of_nonneg_left hwin (hFcd_nn l)
          have hBfx_nn : (0 : ℝ) ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
              (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2 := sq_nonneg _
          exact hbackground_bound _ _ _ _ _ hdecomp hcdl hBfx_nn hW1
        refine le_trans (Finset.sum_le_sum hstep) ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hmaster := lieFirstOrder_piece_normSq_le (I := I) (M := M) g₀
        gP σ' ρ
        (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
          gP g_bg) i
        (C2 i) (Real.sqrt Λcom) (Real.sqrt (fr ^ 2 * (2 * Λcd + 2 * Λfx)))
        ((2 * Qth i) * W)
        (fr ^ 2 * ((∑ l ∈ Finset.range (i + 1), (4 * Fcd l
          + 2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
              (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2)) * W))
        (hC2_nn i) hFS hFT
        (hC2 i _ _ (Real.sqrt Λcom) (Real.sqrt (fr ^ 2 * (2 * Λcd + 2 * Λfx)))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hS0 hT0)
      refine le_trans hmaster (le_of_eq ?_)
      rw [Real.sq_sqrt hΛcom_nn, Real.sq_sqrt (mul_nonneg (by positivity) hΨ0_nn)]
      dsimp only
      exact hfactor _ _ _ _ _ _ _ _
    · have hIsE := not_nonempty_iff.mp hM
      have h0 := SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) (hM := hIsE) g₀ 3 (2 + i)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ gP σ'
            ρ
            (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
              gP g_bg)))
      rw [h0]
      have hP_nn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i *
          (C2 i * ((fr ^ 2 * (2 * Λcd + 2 * Λfx)) * (2 * Qth i)
            + Λcom * (fr ^ 2 * (∑ l ∈ Finset.range (i + 1), (4 * Fcd l
                + 2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
                    (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2))))) := by
        have h1 : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1), (4 * Fcd l
            + 2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
                (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2) :=
          Finset.sum_nonneg fun l _ =>
            add_nonneg (mul_nonneg (by norm_num) (hFcd_nn l))
              (mul_nonneg (by norm_num) (sq_nonneg _))
        have h2 := hQth_nn i
        have h3 := hC2_nn i
        have h4 := operatorFieldApplicationGdiag_nonneg (E := E) i
        have h5 : (0 : ℝ) ≤ 2 * Λcd + 2 * Λfx := by linarith only [hΛcd_nn, hΛfx_nn]
        exact hcoefficient_nonneg _ _ _ _ _ _ _ h4 h3 h5
          (mul_nonneg (by norm_num) h2) hΛcom_nn h1
      dsimp only
      calc
        (0 : ℝ) ^ 2 = 0 := by norm_num
        _ ≤ _ := mul_nonneg hP_nn hW_nn

private theorem lieFirstOrderPiece_psiB_metricPerturbationPath_allOrder_tameEnvelope
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
              (DifferentialGeometry.Analysis.Sobolev.deTurckLieTraceCoeffPiece (I := I) (M := M)
                g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
                (DifferentialGeometry.Analysis.Sobolev.deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M)
                  g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg))‖ ^ 2 ≤
            P i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨Λcom, hΛcom_nn, hLich⟩ :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.exists_lichnerowicz_cometric_metricPerturbationPath_riemannianFiberNormSq_ballUniform
      (I := I) (M := M) g₀ a (R := R) hδ₀
  obtain ⟨Qth, hQth_nn, hQth⟩ :=
    traceHessianCoeff_jetL2_sum_le_of_uniform_jet_bound (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Fpb, hFpb_nn, hFpbJ⟩ :=
    deTurckLieFirstOrderBackgroundCoefficient_jetL2_le_of_uniform_jet_bound (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  obtain ⟨Λpb, Fpb0, hΛpb_nn, hFpb0_nn, hpb⟩ :=
    lieFirstOrder_backgroundCoefficient_bounds (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  have h2A : ∀ k : ℕ, ∃ c : ℝ, 0 ≤ c ∧
      ∀ (S : SmoothCcTensor g₀ 4 2) (T : SmoothCcTensor g₀ 3 4)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x (T.toSection x) ≤ ΛT ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            c * (ΛT ^ 2 * ∑ n ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n S‖ ^ 2
                + ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l T‖ ^ 2) := by
    intro k
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 4 3 2 4 k
    exact ⟨C, hC_nn, fun S T ΛS ΛT h1 h2 h3 h4 => hC S T ΛS ΛT h1 h2 h3 h4⟩
  choose C2 hC2_nn hC2 using h2A
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      (C2 i * ((fr ^ 2 * Λpb) * (2 * Qth i)
        + Λcom * (fr ^ 2 * (2 * ∑ l ∈ Finset.range (i + 1), Fpb l)))), ?_, ?_⟩
  · intro i
    have h1 : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1), Fpb l :=
      Finset.sum_nonneg fun l _ => hFpb_nn l
    have h2 := hQth_nn i
    have h3 := hC2_nn i
    have h4 := operatorFieldApplicationGdiag_nonneg (E := E) i
    positivity
  · intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ i s hs
    set W : ℝ := 1 + ∑ j ∈ Finset.range (i + 2),
      (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) with hW_def
    have hW1 : (1 : ℝ) ≤ W := by
      rw [hW_def]
      have : (0 : ℝ) ≤ ∑ j ∈ Finset.range (i + 2),
          (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hW_nn : (0 : ℝ) ≤ W := le_trans zero_le_one hW1
    by_cases hM : Nonempty M
    · have := hM
      obtain ⟨htie, hδP, hδP_le⟩ :=
        lieFirstOrder_metricPerturbationPath_pack (I := I) (M := M) g₀ hδ₀ T T' hδ_le hδ hδ'_le hδ' hs
      have hδP0 : (0 : ℝ) ≤ (1 - s) * δ' + s * δ :=
        lieFirstOrder_gFibreOpBound_nonneg (I := I) (M := M) g₀ _ hδP
      have hPball := lieFirstOrder_convexPerturbation_ball (I := I) (M := M) g₀ T T' a
        hTball hT'ball hs
      have hs0 : (0 : ℝ) ≤ s := hs.1
      have h1ms : (0 : ℝ) ≤ 1 - s := by linarith [hs.2]
      have hPq : ∀ q : ℕ,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
            2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) := by
        intro q
        have heq := tsmConvex_jet_eq (I := I) (M := M) g₀ T T' s q
        have hle : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
            (convexPerturbation (I := I) g₀ T T' s)‖ ≤
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ := by
          rw [heq]
          calc ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'
                  + s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖
              ≤ ‖(1 - s) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖
                  + ‖s • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ := norm_add_le _ _
            _ = (1 - s) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖
                  + s * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg h1ms, abs_of_nonneg hs0]
            _ ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ +
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ := by
                have hnT := norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T)
                have hnT' := norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T')
                nlinarith
        have hnn : (0 : ℝ) ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
            (convexPerturbation (I := I) g₀ T T' s)‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ -
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖)]
      have hPwin : ∀ w : ℕ, w ≤ i + 2 →
          (1 + ∑ q ∈ Finset.range w,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
              (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤ 2 * W := by
        intro w hw
        have hsum : ∑ q ∈ Finset.range w,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q
              (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2 ≤
            ∑ q ∈ Finset.range w,
              2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) :=
          Finset.sum_le_sum fun q _ => hPq q
        have hmono : ∑ q ∈ Finset.range w,
            2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) ≤
            ∑ q ∈ Finset.range (i + 2),
              2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (finset_range_subset_range_of_le hw)
            (fun _ _ _ => by positivity)
        have hexp : ∑ q ∈ Finset.range (i + 2),
            2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) =
            2 * ∑ q ∈ Finset.range (i + 2),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 q T'‖ ^ 2) := by
          rw [Finset.mul_sum]
        rw [hW_def]
        rw [hexp] at hmono
        linarith [hsum, hmono]
      obtain ⟨hpb0, _⟩ := hpb (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball
      have hS0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((deTurckLieTraceCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ').toSection x) ≤
          (Real.sqrt Λcom) ^ 2 := by
        intro x
        rw [Real.sq_sqrt hΛcom_nn, lieFirstOrder_riemannianFiberNormSq_deTurckLieTraceCoeff_toSection_eq]
        exact (hLich T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x).2
      have hT0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg))).toSection x) ≤
          (Real.sqrt (fr ^ 2 * Λpb)) ^ 2 := by
        intro x
        rw [Real.sq_sqrt (mul_nonneg (by positivity) hΛpb_nn)]
        refine le_trans (lieFirstOrder_riemannianFiberNormSq_sE2_zero_le (I := I) (M := M) g₀ _ x) ?_
        rw [hfr_def]
        exact mul_le_mul_of_nonneg_left (hpb0 x) (by positivity)
      have hFS : ∑ n ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
            (deTurckLieTraceCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ')‖ ^ 2 ≤
          (2 * Qth i) * W := by
        have heq : ∑ n ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
              (deTurckLieTraceCoeff (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ')‖ ^ 2 =
            ∑ n ∈ Finset.range (i + 1),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 n
                (traceHessianCoeff (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2 :=
          Finset.sum_congr rfl fun n _ => lieFirstOrder_normSq_iteratedCovGrad_deTurckLieTraceCoeff_eq (I := I) (M := M)
            g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' n
        rw [heq]
        refine le_trans (hQth (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball i) ?_
        have hwin := hPwin (i + 1) (by omega)
        have := hQth_nn i
        nlinarith
      have hFT : ∑ l ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
              (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)))‖ ^ 2 ≤
          fr ^ 2 * ((2 * ∑ l ∈ Finset.range (i + 1), Fpb l) * W) := by
        have hstep : ∀ l ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
                (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)))‖ ^ 2 ≤
            fr ^ 2 * (Fpb l * (2 * W)) := by
          intro l hl
          refine le_trans (lieFirstOrder_normSq_iteratedCovGrad_sE2_le (I := I) (M := M) g₀ _ l) ?_
          rw [hfr_def]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine le_trans (hFpbJ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball l) ?_
          have hl2 : l + 2 ≤ i + 2 := by
            have := Finset.mem_range.mp hl; omega
          have hwin := hPwin (l + 2) hl2
          have := hFpb_nn l
          nlinarith
        refine le_trans (Finset.sum_le_sum hstep) ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        have : (∑ l ∈ Finset.range (i + 1), Fpb l) * (2 * W) =
            (2 * ∑ l ∈ Finset.range (i + 1), Fpb l) * W := by ring
        rw [this]
      have hmaster := lieFirstOrder_piece_normSq_le (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
        (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) i
        (C2 i) (Real.sqrt Λcom) (Real.sqrt (fr ^ 2 * Λpb))
        ((2 * Qth i) * W) (fr ^ 2 * ((2 * ∑ l ∈ Finset.range (i + 1), Fpb l) * W))
        (hC2_nn i) hFS hFT
        (hC2 i _ _ (Real.sqrt Λcom) (Real.sqrt (fr ^ 2 * Λpb))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hS0 hT0)
      refine le_trans hmaster (le_of_eq ?_)
      rw [Real.sq_sqrt hΛcom_nn, Real.sq_sqrt (mul_nonneg (by positivity) hΛpb_nn)]
      dsimp only
      ring
    · have hIsE := not_nonempty_iff.mp hM
      have h0 := SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) (hM := hIsE) g₀ 3 (2 + i)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ'
            ρ
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)))
      rw [h0]
      have hP_nn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i *
          (C2 i * ((fr ^ 2 * Λpb) * (2 * Qth i)
            + Λcom * (fr ^ 2 * (2 * ∑ l ∈ Finset.range (i + 1), Fpb l)))) := by
        have h1 : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1), Fpb l :=
          Finset.sum_nonneg fun l _ => hFpb_nn l
        have h2 := hQth_nn i
        have h3 := hC2_nn i
        have h4 := operatorFieldApplicationGdiag_nonneg (E := E) i
        positivity
      dsimp only
      nlinarith

private theorem norm_sq_le_of_norm_le_mul_sqrt {V : Type*} [SeminormedAddCommGroup V]
    {v : V} {B Sw W : ℝ} (hSw_sq : Sw ^ 2 = W)
    (h : ‖v‖ ≤ B * Sw) : ‖v‖ ^ 2 ≤ B ^ 2 * W := by
  have h2 := pow_le_pow_left₀ (norm_nonneg v) h 2
  rwa [mul_pow, hSw_sq] at h2

private theorem norm_firstOrder_piece_sum_le {V : Type*} [SeminormedAddCommGroup V]
    {z c₁ b₁ c₂ c₃ c₄ c₅ c₆ b₂ c₇ c₈ c₉ c₁₀ c₁₁ : V} {C B Z : ℝ}
    (hc₁ : ‖c₁‖ ≤ C) (hb₁ : ‖b₁‖ ≤ B) (hc₂ : ‖c₂‖ ≤ C)
    (hc₃ : ‖c₃‖ ≤ C) (hc₄ : ‖c₄‖ ≤ C) (hc₅ : ‖c₅‖ ≤ C)
    (hc₆ : ‖c₆‖ ≤ C) (hb₂ : ‖b₂‖ ≤ B) (hc₇ : ‖c₇‖ ≤ C)
    (hc₈ : ‖c₈‖ ≤ C) (hc₉ : ‖c₉‖ ≤ C) (hc₁₀ : ‖c₁₀‖ ≤ C)
    (hz : ‖z‖ ≤ Z) (hc₁₁ : ‖c₁₁‖ ≤ C) :
    ‖z + (c₁ + b₁ - c₂ - c₃ - c₄ - c₅)
      + (c₆ + b₂ - c₇ - c₈ - c₉ - c₁₀) + c₁₁‖ ≤ 11 * C + 2 * B + Z := by
  have hblock₁ := DifferentialGeometry.Analysis.norm_add_sub_sub_sub_sub_le c₁ b₁ c₂ c₃ c₄ c₅
  have hblock₂ := DifferentialGeometry.Analysis.norm_add_sub_sub_sub_sub_le c₆ b₂ c₇ c₈ c₉ c₁₀
  have htri₁ := norm_add_le
    (z + (c₁ + b₁ - c₂ - c₃ - c₄ - c₅) + (c₆ + b₂ - c₇ - c₈ - c₉ - c₁₀)) c₁₁
  have htri₂ := norm_add_le
    (z + (c₁ + b₁ - c₂ - c₃ - c₄ - c₅)) (c₆ + b₂ - c₇ - c₈ - c₉ - c₁₀)
  have htri₃ := norm_add_le z (c₁ + b₁ - c₂ - c₃ - c₄ - c₅)
  linarith only [hblock₁, hblock₂, htri₁, htri₂, htri₃,
    hc₁, hb₁, hc₂, hc₃, hc₄, hc₅, hc₆, hb₂, hc₇, hc₈, hc₉, hc₁₀, hz, hc₁₁]

theorem deTurckLieFirstOrderCoeff_metricPerturbationPath_allOrder_tameEnvelope
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
              (deTurckLieFirstOrderCoeff (I := I) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨Pc, hPc_nn, hPc⟩ :=
    lieFirstOrderPiece_connectionDifference_metricPerturbationPath_allOrder_tameEnvelope (I := I) (M := M) g₀ a
      ha_super hR hδ₀
  obtain ⟨Pbg, hPbg_nn, hPbg⟩ :=
    lieFirstOrderPiece_connectionDifferenceBackground_metricPerturbationPath_allOrder_tameEnvelope (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  obtain ⟨Pb, hPb_nn, hPb⟩ :=
    lieFirstOrderPiece_psiB_metricPerturbationPath_allOrder_tameEnvelope (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  refine ⟨fun i => (11 * Real.sqrt (Pc i) + 2 * Real.sqrt (Pb i) + Real.sqrt (Pbg i)) ^ 2,
    fun i => sq_nonneg _, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  set g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s with hg₁
  set W : ℝ := 1 + ∑ j ∈ Finset.range (i + 2),
    (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2) with hW_def
  have hW_nn : (0 : ℝ) ≤ W := by
    rw [hW_def]
    positivity
  set Sw : ℝ := Real.sqrt W with hSw_def
  have hSw_nn : 0 ≤ Sw := Real.sqrt_nonneg _
  have hSw_sq : Sw ^ 2 = W := Real.sq_sqrt hW_nn
  have hcd : ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))‖ ≤
        Real.sqrt (Pc i) * Sw := by
    intro σ' ρ
    have h := Real.le_sqrt_of_sq_le
      (hPc T T' hδ_le hδ hδ'_le hδ' hTball hT'ball σ' ρ i s hs)
    rw [Real.sqrt_mul (hPc_nn i)] at h
    exact h
  have hbg : ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ
          (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))‖ ≤
        Real.sqrt (Pbg i) * Sw := by
    intro σ' ρ
    have h := Real.le_sqrt_of_sq_le
      (hPbg T T' hδ_le hδ hδ'_le hδ' hTball hT'ball σ' ρ i s hs)
    rw [Real.sqrt_mul (hPbg_nn i)] at h
    exact h
  have hpb : ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg))‖ ≤
        Real.sqrt (Pb i) * Sw := by
    intro σ' ρ
    have h := Real.le_sqrt_of_sq_le
      (hPb T T' hδ_le hδ hδ'_le hδ' hTball hT'ball σ' ρ i s hs)
    rw [Real.sqrt_mul (hPb_nn i)] at h
    exact h
  rw [deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum (I := I) (M := M) g₀ g₁ g_bg]
  simp only [iteratedCovGrad_add, iteratedCovGrad_sub]
  refine norm_sq_le_of_norm_le_mul_sqrt hSw_sq ?_
  calc
    _ ≤ 11 * (Real.sqrt (Pc i) * Sw) + 2 * (Real.sqrt (Pb i) * Sw)
        + Real.sqrt (Pbg i) * Sw :=
      norm_firstOrder_piece_sum_le
        (hcd lieFirstOrderSigmaA (Equiv.refl (Fin 3)))
        (hpb lieFirstOrderSigmaA (Equiv.refl (Fin 3)))
        (hcd TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3)))
        (hcd lieFirstOrderSigmaD TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation)
        (hcd (Equiv.refl (Fin 4)) Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm)
        (hcd TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm (Equiv.refl (Fin 3)))
        (hcd lieFirstOrderSigmaASwap (Equiv.refl (Fin 3)))
        (hpb lieFirstOrderSigmaASwap (Equiv.refl (Fin 3)))
        (hcd Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3)))
        (hcd lieFirstOrderSigmaDSwap TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation)
        (hcd lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm)
        (hcd TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 (Equiv.refl (Fin 3)))
        (hbg TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation)
        (hcd (Equiv.refl (Fin 4)) TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation)
    _ = (11 * Real.sqrt (Pc i) + 2 * Real.sqrt (Pb i) + Real.sqrt (Pbg i)) * Sw := by
      ring

theorem linearizedRicciFirstOrderCorrectionField_allOrder_tameEnvelope_interface
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
              (linearizedRicciFirstOrderCorrectionField (I := I) g₀ T T' hδ hδ' s)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2 +
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ^ 2)) := by
  classical
  obtain ⟨K, hK_nn, hK⟩ :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.exists_correctionTerm1Field_metricPerturbationPath_jetL2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨K, hK_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i s hs
  have hid :=
    (DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.exists_correctionFieldChristoffelConst
      (I := I) g₀ T T' hδ hδ').choose_spec.choose_spec.2.2.2.2.2
  rw [show linearizedRicciFirstOrderCorrectionField (I := I) g₀ T T' hδ hδ' s =
      DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1Coeff
          (I := I) g₀ T T' hδ hδ' s
        - linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s from hid s]
  exact hK T T' hδ_le hδ hδ'_le hδ' hTball hT'ball i s hs

end DifferentialGeometry.Analysis.Spectral

end
