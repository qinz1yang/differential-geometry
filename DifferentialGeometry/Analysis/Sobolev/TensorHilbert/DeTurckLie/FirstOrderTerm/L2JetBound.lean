module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.PointwiseIdentity
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.JetBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TameBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.EmptyNorm

@[expose] public section

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open DifferentialGeometry.TensorMultilinear
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization (metricPerturbationPath convexPerturbation
  convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem Icc_subset_metricPerturbationPathDomain)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (g0FlatCLM metricComparisonEndomorphism
  metricComparisonEndomorphism_apply metricComparisonEndomorphism_eq_diff_add_id metricComparisonDifferenceEndomorphism
  cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

abbrev lieFirstOrderPiece := @deTurckLieTraceCoeffPiece

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg =
      deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks Geometry.Connection.connectionDifferenceLowOrderPermutation
          (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)
        + (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀)
          + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD Geometry.Connection.connectionDifferenceLowOrderPermutation
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceSwap13Perm (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))
        + (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀)
          + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap Geometry.Connection.connectionDifferenceLowOrderPermutation
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
            (connectionDifferenceSection (I := I) g₁ g₀)
          - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))
        + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Geometry.Connection.connectionDifferenceLowOrderPermutation
            (connectionDifferenceSection (I := I) g₁ g₀) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  have hCLM : ∀ D : Tensor0SSpace 3 I x,
      (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
        (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg).toSection x) D =
      (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks Geometry.Connection.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)
          + (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀)
            + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
              (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD Geometry.Connection.connectionDifferenceLowOrderPermutation
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceSwap13Perm (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀))
          + (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap
            (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀)
            + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap
              (Equiv.refl (Fin 3))
              (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo
              (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap Geometry.Connection.connectionDifferenceLowOrderPermutation
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
              (connectionDifferenceSection (I := I) g₁ g₀)
            - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceCyclePerm123
              (Equiv.refl (Fin 3))
              (connectionDifferenceSection (I := I) g₁ g₀))
          + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Geometry.Connection.connectionDifferenceLowOrderPermutation
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D := by
    intro D
    apply Tensor0SBundle.Tensor0SSpace.toModel_injective (𝕜 := ℝ) (I := I) (s := 2) (x := x)
    change Tensor0SSpace.toModel _ = Tensor0SSpace.toModel _
    apply ContinuousMultilinearMap.ext
    intro w
    exact lieFirstOrder_coeff_pieces_pointwise (I := I) (M := M) g₀ g₁ g_bg x D
      (fun j : Fin 2 => ((w j : E) : TangentSpace I x))
  exact ContinuousLinearMap.ext hCLM

theorem lieFirstOrderPiece_connectionDifference_metricPerturbationPath_jetL2_perOrder_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
                (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀))‖ ^ 2 ≤
            P i := by
  by_cases hM : Nonempty M
  · obtain ⟨Λcom, hΛcom_nn, hLich⟩ :=
      exists_lichnerowicz_cometric_metricPerturbationPath_riemannianFiberNormSq_ballUniform (I := I) (M := M) g₀ a (R := R) hδ₀
    obtain ⟨Q, hQ_nn, hQ⟩ :=
      traceHessianCoeff_metricPerturbationPath_jetL2_perOrder_ballUniform (I := I) (M := M) g₀ a
        ha_super hR hδ₀
    obtain ⟨Λcd, Fcd, hΛcd_nn, hFcd_nn, hcd⟩ :=
      lieFirstOrder_connectionDifference_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
    obtain ⟨C2, hC2_nn, hC2⟩ := lieFirstOrder_twoTerm_top_fn (I := I) (M := M) g₀ a
    refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
        (C2 i * (((Module.finrank ℝ E : ℝ) ^ 2 * Λcd) * (∑ n ∈ Finset.range (i + 1), Q n)
          + Λcom * ((Module.finrank ℝ E : ℝ) ^ 2 * Fcd i))), ?_, ?_⟩
    · intro i
      refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
        (mul_nonneg (hC2_nn i) (add_nonneg ?_ ?_))
      · exact mul_nonneg (mul_nonneg (by positivity) hΛcd_nn)
          (Finset.sum_nonneg fun n _ => hQ_nn n)
      · exact mul_nonneg hΛcom_nn (mul_nonneg (by positivity) (hFcd_nn i))
    · intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ i hi s hs
      have := hM
      obtain ⟨htie, hδP, hδP_le⟩ :=
        lieFirstOrder_metricPerturbationPath_pack (I := I) (M := M) g₀ hδ₀ T T' hδ_le hδ hδ'_le hδ' hs
      have hδP0 : (0 : ℝ) ≤ (1 - s) * δ' + s * δ :=
        lieFirstOrder_gFibreOpBound_nonneg (I := I) (M := M) g₀ _ hδP
      have hPball := lieFirstOrder_convexPerturbation_ball (I := I) (M := M) g₀ T T' a
        hTball hT'ball hs
      obtain ⟨hcd0, hcdL2⟩ := hcd (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball
      have hS0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((deTurckLieTraceCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ').toSection x) ≤
          (Real.sqrt Λcom) ^ 2 := by
        intro x
        rw [Real.sq_sqrt hΛcom_nn, lieFirstOrder_riemannianFiberNormSq_deTurckLieTraceCoeff_toSection_eq]
        exact (hLich T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x).2
      have hFS : ∑ n ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 4 2 n
            (deTurckLieTraceCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ')‖ ^ 2 ≤
          ∑ n ∈ Finset.range (i + 1), Q n := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_le : n ≤ a := by have := Finset.mem_range.mp hn; omega
        rw [lieFirstOrder_normSq_iteratedCovGrad_deTurckLieTraceCoeff_eq]
        exact hQ T T' hδ_le hδ hδ'_le hδ' hTball hT'ball n hn_le s hs
      have hT0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
              g₀))).toSection x) ≤
          (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * Λcd)) ^ 2 := by
        intro x
        rw [Real.sq_sqrt (mul_nonneg (by positivity) hΛcd_nn)]
        refine le_trans (lieFirstOrder_riemannianFiberNormSq_sE2_zero_le (I := I) (M := M) g₀ _ x) ?_
        exact mul_le_mul_of_nonneg_left (hcd0 x) (by positivity)
      have hFT : ∑ l ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 3 4 l
            (slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)))‖ ^ 2 ≤
          (Module.finrank ℝ E : ℝ) ^ 2 * Fcd i := by
        refine le_trans (Finset.sum_le_sum fun l _ =>
          lieFirstOrder_normSq_iteratedCovGrad_sE2_le (I := I) (M := M) g₀ _ l) ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hcdL2 i hi) (by positivity)
      have hmaster := lieFirstOrder_piece_normSq_le (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
        (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀) i
        (C2 i) (Real.sqrt Λcom) (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * Λcd))
        (∑ n ∈ Finset.range (i + 1), Q n) ((Module.finrank ℝ E : ℝ) ^ 2 * Fcd i)
        (hC2_nn i) hFS hFT
        (hC2 i hi _ _ (Real.sqrt Λcom) (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * Λcd))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hS0 hT0)
      refine le_trans hmaster (le_of_eq ?_)
      rw [Real.sq_sqrt hΛcom_nn, Real.sq_sqrt (mul_nonneg (by positivity) hΛcd_nn)]
  · have hIsE := not_nonempty_iff.mp hM
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ i hi s hs
    have h0 := SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) (hM := hIsE) g₀ 3 (2 + i)
      (iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
          (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)))
    rw [h0]
    norm_num

theorem lieFirstOrderPiece_connectionDifferenceBackground_metricPerturbationPath_jetL2_perOrder_ballUniform
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
                (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg))‖ ^ 2 ≤ P i := by
  by_cases hM : Nonempty M
  · obtain ⟨Λcom, hΛcom_nn, hLich⟩ :=
      exists_lichnerowicz_cometric_metricPerturbationPath_riemannianFiberNormSq_ballUniform (I := I) (M := M) g₀ a (R := R) hδ₀
    obtain ⟨Q, hQ_nn, hQ⟩ :=
      traceHessianCoeff_metricPerturbationPath_jetL2_perOrder_ballUniform (I := I) (M := M) g₀ a
        ha_super hR hδ₀
    obtain ⟨Λcd, Fcd, hΛcd_nn, hFcd_nn, hcd⟩ :=
      lieFirstOrder_connectionDifference_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
    obtain ⟨Λfx, hΛfx_nn, hΛfx⟩ :=
      exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 1 2
        (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)
    obtain ⟨C2, hC2_nn, hC2⟩ := lieFirstOrder_twoTerm_top_fn (I := I) (M := M) g₀ a
    refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
        (C2 i * (((Module.finrank ℝ E : ℝ) ^ 2 * (2 * Λcd + 2 * Λfx)) *
            (∑ n ∈ Finset.range (i + 1), Q n)
          + Λcom * ((Module.finrank ℝ E : ℝ) ^ 2 * (2 * Fcd i +
              2 * ∑ l ∈ Finset.range (i + 1),
                ‖iteratedCovGrad (I := I) g₀ 1 2 l
                  (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2)))), ?_, ?_⟩
    · intro i
      refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
        (mul_nonneg (hC2_nn i) (add_nonneg ?_ ?_))
      · refine mul_nonneg (mul_nonneg (by positivity) (by linarith))
          (Finset.sum_nonneg fun n _ => hQ_nn n)
      · refine mul_nonneg hΛcom_nn (mul_nonneg (by positivity) ?_)
        have h1 : (0 : ℝ) ≤ Fcd i := hFcd_nn i
        have h2 : (0 : ℝ) ≤ ∑ l ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 1 2 l
              (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2 :=
          Finset.sum_nonneg fun l _ => sq_nonneg _
        linarith
    · intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ i hi s hs
      have := hM
      obtain ⟨htie, hδP, hδP_le⟩ :=
        lieFirstOrder_metricPerturbationPath_pack (I := I) (M := M) g₀ hδ₀ T T' hδ_le hδ hδ'_le hδ' hs
      have hδP0 : (0 : ℝ) ≤ (1 - s) * δ' + s * δ :=
        lieFirstOrder_gFibreOpBound_nonneg (I := I) (M := M) g₀ _ hδP
      have hPball := lieFirstOrder_convexPerturbation_ball (I := I) (M := M) g₀ T T' a
        hTball hT'ball hs
      obtain ⟨hcd0, hcdL2⟩ := hcd (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball
      have hΨ0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg).toSection x) ≤
          2 * Λcd + 2 * Λfx := by
        intro x
        rw [lieFirstOrder_connectionDifferenceBackground_decomp (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg]
        refine le_trans (riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 1 2 _ _ x) ?_
        have h1 := hcd0 x
        have h2 := hΛfx x
        linarith
      have hΨL2 : ∑ l ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 1 2 l
            (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2 ≤
          2 * Fcd i + 2 * ∑ l ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 1 2 l
              (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2 := by
        have hstep : ∀ l ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 1 2 l
              (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2 ≤
            2 * ‖iteratedCovGrad (I := I) g₀ 1 2 l
                (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)‖ ^ 2 +
              2 * ‖iteratedCovGrad (I := I) g₀ 1 2 l
                (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2 := by
          intro l _
          rw [lieFirstOrder_connectionDifferenceBackground_decomp (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg]
          exact lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 1 2 l _ _
        refine le_trans (Finset.sum_le_sum hstep) ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 := mul_le_mul_of_nonneg_left (hcdL2 i hi) (by norm_num : (0:ℝ) ≤ 2)
        linarith
      have hS0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((deTurckLieTraceCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ').toSection x) ≤
          (Real.sqrt Λcom) ^ 2 := by
        intro x
        rw [Real.sq_sqrt hΛcom_nn, lieFirstOrder_riemannianFiberNormSq_deTurckLieTraceCoeff_toSection_eq]
        exact (hLich T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x).2
      have hFS : ∑ n ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 4 2 n
            (deTurckLieTraceCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ')‖ ^ 2 ≤
          ∑ n ∈ Finset.range (i + 1), Q n := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_le : n ≤ a := by have := Finset.mem_range.mp hn; omega
        rw [lieFirstOrder_normSq_iteratedCovGrad_deTurckLieTraceCoeff_eq]
        exact hQ T T' hδ_le hδ hδ'_le hδ' hTball hT'ball n hn_le s hs
      have hΨ0_nn : (0 : ℝ) ≤ 2 * Λcd + 2 * Λfx := by linarith
      have hT0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2
            (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg))).toSection x) ≤
          (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * (2 * Λcd + 2 * Λfx))) ^ 2 := by
        intro x
        rw [Real.sq_sqrt (mul_nonneg (by positivity) hΨ0_nn)]
        refine le_trans (lieFirstOrder_riemannianFiberNormSq_sE2_zero_le (I := I) (M := M) g₀ _ x) ?_
        exact mul_le_mul_of_nonneg_left (hΨ0 x) (by positivity)
      have hFT : ∑ l ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 3 4 l
            (slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2
              (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)))‖ ^ 2 ≤
          (Module.finrank ℝ E : ℝ) ^ 2 * (2 * Fcd i + 2 * ∑ l ∈ Finset.range (i + 1),
            ‖iteratedCovGrad (I := I) g₀ 1 2 l
              (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2) := by
        refine le_trans (Finset.sum_le_sum fun l _ =>
          lieFirstOrder_normSq_iteratedCovGrad_sE2_le (I := I) (M := M) g₀ _ l) ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hΨL2 (by positivity)
      have hmaster := lieFirstOrder_piece_normSq_le (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
        (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) i
        (C2 i) (Real.sqrt Λcom)
        (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * (2 * Λcd + 2 * Λfx)))
        (∑ n ∈ Finset.range (i + 1), Q n)
        ((Module.finrank ℝ E : ℝ) ^ 2 * (2 * Fcd i + 2 * ∑ l ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 1 2 l
            (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2))
        (hC2_nn i) hFS hFT
        (hC2 i hi _ _ (Real.sqrt Λcom)
          (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * (2 * Λcd + 2 * Λfx)))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hS0 hT0)
      refine le_trans hmaster (le_of_eq ?_)
      rw [Real.sq_sqrt hΛcom_nn, Real.sq_sqrt (mul_nonneg (by positivity) hΨ0_nn)]
  · have hIsE := not_nonempty_iff.mp hM
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ i hi s hs
    have h0 := SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) (hM := hIsE) g₀ 3 (2 + i)
      (iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
          (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)))
    rw [h0]
    norm_num

theorem lieFirstOrderPiece_psiB_metricPerturbationPath_jetL2_perOrder_ballUniform
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
                (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg))‖ ^ 2 ≤ P i := by
  by_cases hM : Nonempty M
  · obtain ⟨Λcom, hΛcom_nn, hLich⟩ :=
      exists_lichnerowicz_cometric_metricPerturbationPath_riemannianFiberNormSq_ballUniform (I := I) (M := M) g₀ a (R := R) hδ₀
    obtain ⟨Q, hQ_nn, hQ⟩ :=
      traceHessianCoeff_metricPerturbationPath_jetL2_perOrder_ballUniform (I := I) (M := M) g₀ a
        ha_super hR hδ₀
    obtain ⟨Λpb, Fpb, hΛpb_nn, hFpb_nn, hpb⟩ :=
      lieFirstOrder_backgroundCoefficient_bounds (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
    obtain ⟨C2, hC2_nn, hC2⟩ := lieFirstOrder_twoTerm_top_fn (I := I) (M := M) g₀ a
    refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
        (C2 i * (((Module.finrank ℝ E : ℝ) ^ 2 * Λpb) * (∑ n ∈ Finset.range (i + 1), Q n)
          + Λcom * ((Module.finrank ℝ E : ℝ) ^ 2 * Fpb i))), ?_, ?_⟩
    · intro i
      refine mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
        (mul_nonneg (hC2_nn i) (add_nonneg ?_ ?_))
      · exact mul_nonneg (mul_nonneg (by positivity) hΛpb_nn)
          (Finset.sum_nonneg fun n _ => hQ_nn n)
      · exact mul_nonneg hΛcom_nn (mul_nonneg (by positivity) (hFpb_nn i))
    · intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ i hi s hs
      have := hM
      obtain ⟨htie, hδP, hδP_le⟩ :=
        lieFirstOrder_metricPerturbationPath_pack (I := I) (M := M) g₀ hδ₀ T T' hδ_le hδ hδ'_le hδ' hs
      have hδP0 : (0 : ℝ) ≤ (1 - s) * δ' + s * δ :=
        lieFirstOrder_gFibreOpBound_nonneg (I := I) (M := M) g₀ _ hδP
      have hPball := lieFirstOrder_convexPerturbation_ball (I := I) (M := M) g₀ T T' a
        hTball hT'ball hs
      obtain ⟨hpb0, hpbL2⟩ := hpb (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball
      have hS0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((deTurckLieTraceCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ').toSection x) ≤
          (Real.sqrt Λcom) ^ 2 := by
        intro x
        rw [Real.sq_sqrt hΛcom_nn, lieFirstOrder_riemannianFiberNormSq_deTurckLieTraceCoeff_toSection_eq]
        exact (hLich T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x).2
      have hFS : ∑ n ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 4 2 n
            (deTurckLieTraceCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ')‖ ^ 2 ≤
          ∑ n ∈ Finset.range (i + 1), Q n := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_le : n ≤ a := by have := Finset.mem_range.mp hn; omega
        rw [lieFirstOrder_normSq_iteratedCovGrad_deTurckLieTraceCoeff_eq]
        exact hQ T T' hδ_le hδ hδ'_le hδ' hTball hT'ball n hn_le s hs
      have hT0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg))).toSection x) ≤
          (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * Λpb)) ^ 2 := by
        intro x
        rw [Real.sq_sqrt (mul_nonneg (by positivity) hΛpb_nn)]
        refine le_trans (lieFirstOrder_riemannianFiberNormSq_sE2_zero_le (I := I) (M := M) g₀ _ x) ?_
        exact mul_le_mul_of_nonneg_left (hpb0 x) (by positivity)
      have hFT : ∑ l ∈ Finset.range (i + 1),
          ‖iteratedCovGrad (I := I) g₀ 3 4 l
            (slotExtend (I := I) (M := M) g₀ 2 3 (slotExtend (I := I) (M := M) g₀ 1 2
              (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)))‖ ^ 2 ≤
          (Module.finrank ℝ E : ℝ) ^ 2 * Fpb i := by
        refine le_trans (Finset.sum_le_sum fun l _ =>
          lieFirstOrder_normSq_iteratedCovGrad_sE2_le (I := I) (M := M) g₀ _ l) ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hpbL2 i hi) (by positivity)
      have hmaster := lieFirstOrder_piece_normSq_le (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
        (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) i
        (C2 i) (Real.sqrt Λcom) (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * Λpb))
        (∑ n ∈ Finset.range (i + 1), Q n) ((Module.finrank ℝ E : ℝ) ^ 2 * Fpb i)
        (hC2_nn i) hFS hFT
        (hC2 i hi _ _ (Real.sqrt Λcom) (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2 * Λpb))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hS0 hT0)
      refine le_trans hmaster (le_of_eq ?_)
      rw [Real.sq_sqrt hΛcom_nn, Real.sq_sqrt (mul_nonneg (by positivity) hΛpb_nn)]
  · have hIsE := not_nonempty_iff.mp hM
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ i hi s hs
    have h0 := SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) (hM := hIsE) g₀ 3 (2 + i)
      (iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)))
    rw [h0]
    norm_num

theorem lieFirstOrderPiece_connectionDifference_pointwise_perturbation_bound
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
              ((deTurckLieTraceCoeffPiece (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
                (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
                  g₀)).toSection x) ≤ Λ := by
  by_cases hM : Nonempty M
  · obtain ⟨Λcom, hΛcom_nn, hLich⟩ :=
      exists_lichnerowicz_cometric_metricPerturbationPath_riemannianFiberNormSq_ballUniform (I := I) (M := M) g₀ a (R := R) hδ₀
    obtain ⟨Λcd, Fcd, hΛcd_nn, hFcd_nn, hcd⟩ :=
      lieFirstOrder_connectionDifference_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
    refine ⟨Λcom * ((Module.finrank ℝ E : ℝ) ^ 2 * Λcd),
      mul_nonneg hΛcom_nn (mul_nonneg (by positivity) hΛcd_nn), ?_⟩
    intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ s hs x
    have := hM
    obtain ⟨htie, hδP, hδP_le⟩ :=
      lieFirstOrder_metricPerturbationPath_pack (I := I) (M := M) g₀ hδ₀ T T' hδ_le hδ hδ'_le hδ' hs
    have hδP0 : (0 : ℝ) ≤ (1 - s) * δ' + s * δ :=
      lieFirstOrder_gFibreOpBound_nonneg (I := I) (M := M) g₀ _ hδP
    have hPball := lieFirstOrder_convexPerturbation_ball (I := I) (M := M) g₀ T T' a
      hTball hT'ball hs
    obtain ⟨hcd0, _⟩ := hcd (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball
    refine le_trans (lieFirstOrder_piece_riemannianFiberNormSq_le (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
      (connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀) x) ?_
    have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((deTurckLieTraceCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ').toSection x) ≤ Λcom := by
      rw [lieFirstOrder_riemannianFiberNormSq_deTurckLieTraceCoeff_toSection_eq]
      exact (hLich T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x).2
    have h2 : (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            g₀).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * Λcd :=
      mul_le_mul_of_nonneg_left (hcd0 x) (by positivity)
    refine mul_le_mul h1 h2 ?_ hΛcom_nn
    exact mul_nonneg (by positivity)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 2 x _)
  · have hIsE := not_nonempty_iff.mp hM
    exact ⟨0, le_rfl, fun T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ s hs x =>
      (hIsE.false x).elim⟩

theorem lieFirstOrderPiece_connectionDifferenceBackground_pointwise_perturbation_bound
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
              ((deTurckLieTraceCoeffPiece (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
                (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)).toSection x) ≤ Λ := by
  by_cases hM : Nonempty M
  · obtain ⟨Λcom, hΛcom_nn, hLich⟩ :=
      exists_lichnerowicz_cometric_metricPerturbationPath_riemannianFiberNormSq_ballUniform (I := I) (M := M) g₀ a (R := R) hδ₀
    obtain ⟨Λcd, Fcd, hΛcd_nn, hFcd_nn, hcd⟩ :=
      lieFirstOrder_connectionDifference_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
    obtain ⟨Λfx, hΛfx_nn, hΛfx⟩ :=
      exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 1 2
        (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)
    refine ⟨Λcom * ((Module.finrank ℝ E : ℝ) ^ 2 * (2 * Λcd + 2 * Λfx)),
      mul_nonneg hΛcom_nn (mul_nonneg (by positivity) (by linarith)), ?_⟩
    intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ s hs x
    have := hM
    obtain ⟨htie, hδP, hδP_le⟩ :=
      lieFirstOrder_metricPerturbationPath_pack (I := I) (M := M) g₀ hδ₀ T T' hδ_le hδ hδ'_le hδ' hs
    have hδP0 : (0 : ℝ) ≤ (1 - s) * δ' + s * δ :=
      lieFirstOrder_gFibreOpBound_nonneg (I := I) (M := M) g₀ _ hδP
    have hPball := lieFirstOrder_convexPerturbation_ball (I := I) (M := M) g₀ T T' a
      hTball hT'ball hs
    obtain ⟨hcd0, _⟩ := hcd (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball
    refine le_trans (lieFirstOrder_piece_riemannianFiberNormSq_le (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
      (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) x) ?_
    have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((deTurckLieTraceCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ').toSection x) ≤ Λcom := by
      rw [lieFirstOrder_riemannianFiberNormSq_deTurckLieTraceCoeff_toSection_eq]
      exact (hLich T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x).2
    have hΨ0 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
        ((deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg).toSection x) ≤
        2 * Λcd + 2 * Λfx := by
      rw [lieFirstOrder_connectionDifferenceBackground_decomp (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg]
      refine le_trans (riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 1 2 _ _ x) ?_
      have h2 := hcd0 x
      have h3 := hΛfx x
      linarith
    have h2 : (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * (2 * Λcd + 2 * Λfx) :=
      mul_le_mul_of_nonneg_left hΨ0 (by positivity)
    refine mul_le_mul h1 h2 ?_ hΛcom_nn
    exact mul_nonneg (by positivity)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 2 x _)
  · have hIsE := not_nonempty_iff.mp hM
    exact ⟨0, le_rfl, fun T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ s hs x =>
      (hIsE.false x).elim⟩

theorem lieFirstOrderPiece_psiB_metricPerturbationPath_riemannianFiberNormSq_order0_ballUniform
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
              ((deTurckLieTraceCoeffPiece (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
                (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)).toSection x) ≤ Λ := by
  by_cases hM : Nonempty M
  · obtain ⟨Λcom, hΛcom_nn, hLich⟩ :=
      exists_lichnerowicz_cometric_metricPerturbationPath_riemannianFiberNormSq_ballUniform (I := I) (M := M) g₀ a (R := R) hδ₀
    obtain ⟨Λpb, Fpb, hΛpb_nn, hFpb_nn, hpb⟩ :=
      lieFirstOrder_backgroundCoefficient_bounds (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
    refine ⟨Λcom * ((Module.finrank ℝ E : ℝ) ^ 2 * Λpb),
      mul_nonneg hΛcom_nn (mul_nonneg (by positivity) hΛpb_nn), ?_⟩
    intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ s hs x
    have := hM
    obtain ⟨htie, hδP, hδP_le⟩ :=
      lieFirstOrder_metricPerturbationPath_pack (I := I) (M := M) g₀ hδ₀ T T' hδ_le hδ hδ'_le hδ' hs
    have hδP0 : (0 : ℝ) ≤ (1 - s) * δ' + s * δ :=
      lieFirstOrder_gFibreOpBound_nonneg (I := I) (M := M) g₀ _ hδP
    have hPball := lieFirstOrder_convexPerturbation_ball (I := I) (M := M) g₀ T T' a
      hTball hT'ball hs
    obtain ⟨hpb0, _⟩ := hpb (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (convexPerturbation (I := I) g₀ T T' s) htie hδP_le hδP0 hδP hPball
    refine le_trans (lieFirstOrder_piece_riemannianFiberNormSq_le (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ' ρ
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) x) ?_
    have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((deTurckLieTraceCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) σ').toSection x) ≤ Λcom := by
      rw [lieFirstOrder_riemannianFiberNormSq_deTurckLieTraceCoeff_toSection_eq]
      exact (hLich T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs x).2
    have h2 : (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * Λpb :=
      mul_le_mul_of_nonneg_left (hpb0 x) (by positivity)
    refine mul_le_mul h1 h2 ?_ hΛcom_nn
    exact mul_nonneg (by positivity)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 2 x _)
  · have hIsE := not_nonempty_iff.mp hM
    exact ⟨0, le_rfl, fun T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball σ' ρ s hs x =>
      (hIsE.false x).elim⟩

private theorem lieFirstOrder_norm_sq_le_of_norm_le {V : Type*} [SeminormedAddCommGroup V]
    {v : V} {S : ℝ} (h : ‖v‖ ≤ S) : ‖v‖ ^ 2 ≤ S ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg v) h 2

private theorem lieFirstOrder_norm_le_sqrt {V : Type*} [SeminormedAddCommGroup V]
    {v : V} {P : ℝ} (h : ‖v‖ ^ 2 ≤ P) : ‖v‖ ≤ Real.sqrt P := by
  have h1 : ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
  rw [h1]
  exact Real.sqrt_le_sqrt h

theorem deTurckLieFirstOrderCoeff_metricPerturbationPath_jetL2_perOrder_ballUniform
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ P : ℕ → ℝ, (∀ i, 0 ≤ P i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
              (deTurckLieFirstOrderCoeff (I := I) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2 ≤ P i := by
  obtain ⟨Pc, hPc_nn, hPc⟩ :=
    lieFirstOrderPiece_connectionDifference_metricPerturbationPath_jetL2_perOrder_ballUniform (I := I) (M := M) g₀ a
      ha_super hR hδ₀
  obtain ⟨Pbg, hPbg_nn, hPbg⟩ :=
    lieFirstOrderPiece_connectionDifferenceBackground_metricPerturbationPath_jetL2_perOrder_ballUniform (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  obtain ⟨Pb, hPb_nn, hPb⟩ :=
    lieFirstOrderPiece_psiB_metricPerturbationPath_jetL2_perOrder_ballUniform (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  refine ⟨fun i => (11 * Real.sqrt (Pc i) + 2 * Real.sqrt (Pb i) + Real.sqrt (Pbg i)) ^ 2,
    fun i => sq_nonneg _, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball i hi s hs
  set g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s with hg₁
  have hcd : ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      ‖iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ (connectionDifferenceSection (I := I) g₁ g₀))‖ ≤
        Real.sqrt (Pc i) := fun σ' ρ =>
    lieFirstOrder_norm_le_sqrt (hPc T T' hδ_le hδ hδ'_le hδ' hTball hT'ball σ' ρ i hi s hs)
  have hbg : ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      ‖iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ
          (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))‖ ≤
        Real.sqrt (Pbg i) := fun σ' ρ =>
    lieFirstOrder_norm_le_sqrt (hPbg T T' hδ_le hδ hδ'_le hδ' hTball hT'ball σ' ρ i hi s hs)
  have hpb : ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      ‖iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg))‖ ≤
        Real.sqrt (Pb i) := fun σ' ρ =>
    lieFirstOrder_norm_le_sqrt (hPb T T' hδ_le hδ hδ'_le hδ' hTball hT'ball σ' ρ i hi s hs)
  rw [deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum (I := I) (M := M) g₀ g₁ g_bg]
  simp only [iteratedCovGrad_add, iteratedCovGrad_sub]
  refine lieFirstOrder_norm_sq_le_of_norm_le ?_
  have hsqrtPc_nn : 0 ≤ Real.sqrt (Pc i) := Real.sqrt_nonneg _
  have hsqrtPb_nn : 0 ≤ Real.sqrt (Pb i) := Real.sqrt_nonneg _
  have hblock1 := DifferentialGeometry.Analysis.norm_add_sub_sub_sub_sub_le
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
        (connectionDifferenceSection (I := I) g₁ g₀)))
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
        (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)))
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
        (connectionDifferenceSection (I := I) g₁ g₀)))
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD Geometry.Connection.connectionDifferenceLowOrderPermutation
        (connectionDifferenceSection (I := I) g₁ g₀)))
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
        (connectionDifferenceSection (I := I) g₁ g₀)))
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceSwap13Perm (Equiv.refl (Fin 3))
        (connectionDifferenceSection (I := I) g₁ g₀)))
  have hblock2 := DifferentialGeometry.Analysis.norm_add_sub_sub_sub_sub_le
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
        (connectionDifferenceSection (I := I) g₁ g₀)))
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
        (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)))
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
        (connectionDifferenceSection (I := I) g₁ g₀)))
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap Geometry.Connection.connectionDifferenceLowOrderPermutation
        (connectionDifferenceSection (I := I) g₁ g₀)))
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
        (connectionDifferenceSection (I := I) g₁ g₀)))
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
        (connectionDifferenceSection (I := I) g₁ g₀)))
  have htri1 := norm_add_le
    (iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks Geometry.Connection.connectionDifferenceLowOrderPermutation
          (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))
      + (iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))
        + iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD Geometry.Connection.connectionDifferenceLowOrderPermutation
            (connectionDifferenceSection (I := I) g₁ g₀))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
            (connectionDifferenceSection (I := I) g₁ g₀))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceSwap13Perm (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀)))
      + (iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))
        + iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap Geometry.Connection.connectionDifferenceLowOrderPermutation
            (connectionDifferenceSection (I := I) g₁ g₀))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
            (connectionDifferenceSection (I := I) g₁ g₀))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))))
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Geometry.Connection.connectionDifferenceLowOrderPermutation
        (connectionDifferenceSection (I := I) g₁ g₀)))
  have htri2 := norm_add_le
    (iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks Geometry.Connection.connectionDifferenceLowOrderPermutation
          (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))
      + (iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))
        + iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD Geometry.Connection.connectionDifferenceLowOrderPermutation
            (connectionDifferenceSection (I := I) g₁ g₀))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
            (connectionDifferenceSection (I := I) g₁ g₀))
        - iteratedCovGrad (I := I) g₀ 3 2 i
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceSwap13Perm (Equiv.refl (Fin 3))
            (connectionDifferenceSection (I := I) g₁ g₀))))
    (iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
          (connectionDifferenceSection (I := I) g₁ g₀))
      + iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg))
      - iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
          (connectionDifferenceSection (I := I) g₁ g₀))
      - iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap Geometry.Connection.connectionDifferenceLowOrderPermutation
          (connectionDifferenceSection (I := I) g₁ g₀))
      - iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
          (connectionDifferenceSection (I := I) g₁ g₀))
      - iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
          (connectionDifferenceSection (I := I) g₁ g₀)))
  have htri3 := norm_add_le
    (iteratedCovGrad (I := I) g₀ 3 2 i
      (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks Geometry.Connection.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
    (iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
          (connectionDifferenceSection (I := I) g₁ g₀))
      + iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg))
      - iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
          (connectionDifferenceSection (I := I) g₁ g₀))
      - iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD Geometry.Connection.connectionDifferenceLowOrderPermutation
          (connectionDifferenceSection (I := I) g₁ g₀))
      - iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
          (connectionDifferenceSection (I := I) g₁ g₀))
      - iteratedCovGrad (I := I) g₀ 3 2 i
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceSwap13Perm (Equiv.refl (Fin 3))
          (connectionDifferenceSection (I := I) g₁ g₀)))
  have h1 := hcd lieFirstOrderSigmaA (Equiv.refl (Fin 3))
  have h2 := hpb lieFirstOrderSigmaA (Equiv.refl (Fin 3))
  have h3 := hcd Spectral.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
  have h4 := hcd lieFirstOrderSigmaD Geometry.Connection.connectionDifferenceLowOrderPermutation
  have h5 := hcd (Equiv.refl (Fin 4)) Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
  have h6 := hcd Parabolic.TensorSpectral.fourTraceSwap13Perm (Equiv.refl (Fin 3))
  have h7 := hcd lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
  have h8 := hpb lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
  have h9 := hcd Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
  have h10 := hcd lieFirstOrderSigmaDSwap Geometry.Connection.connectionDifferenceLowOrderPermutation
  have h11 := hcd lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
  have h12 := hcd Parabolic.TensorSpectral.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
  have h13 := hbg Spectral.ricciQuadraticPermutationSwapBlocks Geometry.Connection.connectionDifferenceLowOrderPermutation
  have h14 := hcd (Equiv.refl (Fin 4)) Geometry.Connection.connectionDifferenceLowOrderPermutation
  linarith [htri1, htri2, htri3, hblock1, hblock2]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieFirstOrder_riemannianFiberNormSq_block6_le (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (b1 b2 b3 b4 b5 b6 : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (b1 - b2 - b3 - b4 - b5 - b6) ≤
      32 * riemannianFiberNormSq (I := I) (M := M) g r s x b1 +
        32 * riemannianFiberNormSq (I := I) (M := M) g r s x b2 +
        16 * riemannianFiberNormSq (I := I) (M := M) g r s x b3 +
        8 * riemannianFiberNormSq (I := I) (M := M) g r s x b4 +
        4 * riemannianFiberNormSq (I := I) (M := M) g r s x b5 +
        2 * riemannianFiberNormSq (I := I) (M := M) g r s x b6 := by
  have h6 := riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 - b2 - b3 - b4 - b5) b6
  have h5 := riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 - b2 - b3 - b4) b5
  have h4 := riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 - b2 - b3) b4
  have h3 := riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 - b2) b3
  have h2 := riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x b1 b2
  have hn5 := riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x b5
  have hn6 := riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x b6
  linarith

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieFirstOrder_riemannianFiberNormSq_block6_le' (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (b1 b2 b3 b4 b5 b6 : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (b1 + b2 - b3 - b4 - b5 - b6) ≤
      32 * riemannianFiberNormSq (I := I) (M := M) g r s x b1 +
        32 * riemannianFiberNormSq (I := I) (M := M) g r s x b2 +
        16 * riemannianFiberNormSq (I := I) (M := M) g r s x b3 +
        8 * riemannianFiberNormSq (I := I) (M := M) g r s x b4 +
        4 * riemannianFiberNormSq (I := I) (M := M) g r s x b5 +
        2 * riemannianFiberNormSq (I := I) (M := M) g r s x b6 := by
  have h6 := riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 + b2 - b3 - b4 - b5) b6
  have h5 := riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 + b2 - b3 - b4) b5
  have h4 := riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 + b2 - b3) b4
  have h3 := riemannianFiberNormSq_sub_le_pt (I := I) (M := M) g r s x (b1 + b2) b3
  have h2 := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x b1 b2
  have hn5 := riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x b5
  have hn6 := riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x b6
  linarith

theorem deTurckLieFirstOrderCoeff_metricPerturbationPath_riemannianFiberNormSq_order0_ballUniform
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad (I := I) g₀ 0 2 j T'‖ ≤ R) →
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
              ((deTurckLieFirstOrderCoeff (I := I) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg).toSection x) ≤ Λ := by
  obtain ⟨Λc, hΛc_nn, hΛc⟩ :=
    lieFirstOrderPiece_connectionDifference_pointwise_perturbation_bound (I := I) (M := M) g₀ a
      ha_super hR hδ₀
  obtain ⟨Λbg, hΛbg_nn, hΛbg⟩ :=
    lieFirstOrderPiece_connectionDifferenceBackground_pointwise_perturbation_bound (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  obtain ⟨Λb, hΛb_nn, hΛb⟩ :=
    lieFirstOrderPiece_psiB_metricPerturbationPath_riemannianFiberNormSq_order0_ballUniform (I := I) (M := M) g₀ g_bg a
      ha_super hR hδ₀
  refine ⟨8 * Λbg + 800 * Λc + 400 * Λb, by linarith, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball s hs x
  set g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s with hg₁
  have hcd : ∀ (σ' : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
        ((deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' ρ
          (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤ Λc := fun σ' ρ =>
    hΛc T T' hδ_le hδ hδ'_le hδ' hTball hT'ball σ' ρ s hs x
  have hbg : riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
      ((deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks Geometry.Connection.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤ Λbg :=
    hΛbg T T' hδ_le hδ hδ'_le hδ' hTball hT'ball Spectral.ricciQuadraticPermutationSwapBlocks Geometry.Connection.connectionDifferenceLowOrderPermutation s hs x
  have hpb : ∀ (σ' : Equiv.Perm (Fin 4)),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
        ((deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ' (Equiv.refl (Fin 3))
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤ Λb := fun σ' =>
    hΛb T T' hδ_le hδ hδ'_le hδ' hTball hT'ball σ' (Equiv.refl (Fin 3)) s hs x
  have hsec := congrArg (fun (W : SmoothCcTensor g₀ 3 2) =>
      (show TensorRSSpace 3 2 I x from W.toSection x))
    (deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum (I := I) (M := M) g₀ g₁ g_bg)
  simp only [SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply] at hsec
  rw [hsec]
  set A := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks Geometry.Connection.connectionDifferenceLowOrderPermutation
      (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
  set B1 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
  set B2 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
  set B3 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
  set B4 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD Geometry.Connection.connectionDifferenceLowOrderPermutation
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
  set B5 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
  set B6 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceSwap13Perm (Equiv.refl (Fin 3))
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
  set C1 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
  set C2 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
  set C3 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
  set C4 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap Geometry.Connection.connectionDifferenceLowOrderPermutation
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
  set C5 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
  set C6 := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Parabolic.TensorSpectral.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
  set Dz := (show TensorRSSpace 3 2 I x from
    (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Geometry.Connection.connectionDifferenceLowOrderPermutation
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
  have houter1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 2 x
    (A + (B1 + B2 - B3 - B4 - B5 - B6) + (C1 + C2 - C3 - C4 - C5 - C6)) Dz
  have houter2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 2 x
    (A + (B1 + B2 - B3 - B4 - B5 - B6)) (C1 + C2 - C3 - C4 - C5 - C6)
  have houter3 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 2 x
    A (B1 + B2 - B3 - B4 - B5 - B6)
  have hblkB := lieFirstOrder_riemannianFiberNormSq_block6_le' (I := I) (M := M) g₀ 3 2 x B1 B2 B3 B4 B5 B6
  have hblkC := lieFirstOrder_riemannianFiberNormSq_block6_le' (I := I) (M := M) g₀ 3 2 x C1 C2 C3 C4 C5 C6
  have e1 := hcd lieFirstOrderSigmaA (Equiv.refl (Fin 3))
  have e2 := hpb lieFirstOrderSigmaA
  have e3 := hcd Spectral.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
  have e4 := hcd lieFirstOrderSigmaD Geometry.Connection.connectionDifferenceLowOrderPermutation
  have e5 := hcd (Equiv.refl (Fin 4)) Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
  have e6 := hcd Parabolic.TensorSpectral.fourTraceSwap13Perm (Equiv.refl (Fin 3))
  have e7 := hcd lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
  have e8 := hpb lieFirstOrderSigmaASwap
  have e9 := hcd Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
  have e10 := hcd lieFirstOrderSigmaDSwap Geometry.Connection.connectionDifferenceLowOrderPermutation
  have e11 := hcd lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
  have e12 := hcd Parabolic.TensorSpectral.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
  have e14 := hcd (Equiv.refl (Fin 4)) Geometry.Connection.connectionDifferenceLowOrderPermutation
  linarith [houter1, houter2, houter3, hblkB, hblkC, hbg, hΛc_nn, hΛb_nn, hΛbg_nn]

end DifferentialGeometry.Analysis.Sobolev

end

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.CurvatureCoefficientDifferenceJetTower
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Analysis.Sobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private abbrev jet
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (W : SmoothCcTensor g r s) : ℝ :=
  ∑ i ∈ Finset.range n,
    ‖iteratedCovGrad (I := I) g r s i W‖ ^ 2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem low_grid_nonneg
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    (k : ℕ) (x : M) :
    0 ≤ lowJetGrid (I := I) (M := M) g P k x := by
  unfold lowJetGrid
  exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun e _ =>
    Finset.prod_nonneg fun m _ =>
      riemannianFiberNormSq_nonneg (I := I) (M := M) g
        0 (2 + e m) x _

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet_add
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (A B : SmoothCcTensor g r s) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : jet (I := I) (M := M) g r s n A ≤ a ^ 2)
    (hB : jet (I := I) (M := M) g r s n B ≤ b ^ 2) :
    jet (I := I) (M := M) g r s n (A + B) ≤
      (2 * (a + b)) ^ 2 := by
  have hterm : ∀ i ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g r s i (A + B)‖ ^ 2 ≤
        2 * (‖iteratedCovGrad (I := I) g r s i A‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g r s i B‖ ^ 2) := by
    intro i hi
    rw [iteratedCovGrad_add]
    have htri := norm_add_le
      (iteratedCovGrad (I := I) g r s i A)
      (iteratedCovGrad (I := I) g r s i B)
    nlinarith [norm_nonneg (iteratedCovGrad (I := I) g r s i A),
      norm_nonneg (iteratedCovGrad (I := I) g r s i B),
      norm_nonneg (iteratedCovGrad (I := I) g r s i A +
        iteratedCovGrad (I := I) g r s i B),
      sq_nonneg (‖iteratedCovGrad (I := I) g r s i A‖ -
        ‖iteratedCovGrad (I := I) g r s i B‖)]
  have hsum := Finset.sum_le_sum hterm
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  calc
    _ ≤ 2 * (jet (I := I) (M := M) g r s n A +
          jet (I := I) (M := M) g r s n B) := by
      simpa only [mul_add] using hsum
    _ ≤ 2 * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)
    _ ≤ (2 * (a + b)) ^ 2 := by
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet_sub
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (A B : SmoothCcTensor g r s) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : jet (I := I) (M := M) g r s n A ≤ a ^ 2)
    (hB : jet (I := I) (M := M) g r s n B ≤ b ^ 2) :
    jet (I := I) (M := M) g r s n (A - B) ≤
      (2 * (a + b)) ^ 2 := by
  have hterm : ∀ i ∈ Finset.range n,
      ‖iteratedCovGrad (I := I) g r s i (A - B)‖ ^ 2 ≤
        2 * (‖iteratedCovGrad (I := I) g r s i A‖ ^ 2 +
          ‖iteratedCovGrad (I := I) g r s i B‖ ^ 2) := by
    intro i hi
    rw [iteratedCovGrad_sub]
    have htri := norm_sub_le
      (iteratedCovGrad (I := I) g r s i A)
      (iteratedCovGrad (I := I) g r s i B)
    nlinarith [norm_nonneg (iteratedCovGrad (I := I) g r s i A),
      norm_nonneg (iteratedCovGrad (I := I) g r s i B),
      norm_nonneg (iteratedCovGrad (I := I) g r s i A -
        iteratedCovGrad (I := I) g r s i B),
      sq_nonneg (‖iteratedCovGrad (I := I) g r s i A‖ -
        ‖iteratedCovGrad (I := I) g r s i B‖)]
  have hsum := Finset.sum_le_sum hterm
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  calc
    _ ≤ 2 * (jet (I := I) (M := M) g r s n A +
          jet (I := I) (M := M) g r s n B) := by
      simpa only [mul_add] using hsum
    _ ≤ 2 * (a ^ 2 + b ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)
    _ ≤ (2 * (a + b)) ^ 2 := by
      nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private theorem conn_norm_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 1 2 i
        (connectionDifferenceSection (I := I) g₁ g₀)‖ =
      ‖iteratedCovGrad (I := I) g₀ 0 3 i
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ := by
  refine eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 1 (2 + i),
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 0 (3 + i)]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      (metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i x).symm)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem raise_dom_normSq
    (g : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 3))
    (W : SmoothCcTensor g 0 3) (i : ℕ) :
    ‖iteratedCovGrad (I := I) g 1 2 i
        (cometricRaiseSlot0Field (I := I) (M := M) g 1
          (domDomCongrSection (I := I) g σ W))‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g 0 3 i W‖ ^ 2 := by
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  refine MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_)
  change riemannianFiberNormSq (I := I) (M := M) g 1 (2 + i) x
      ((iteratedCovGrad (I := I) g 1 2 i
        (cometricRaiseSlot0Field (I := I) (M := M) g 1
          (domDomCongrSection (I := I) g σ W))).toSection x) =
    riemannianFiberNormSq (I := I) (M := M) g 0 (3 + i) x
      ((iteratedCovGrad (I := I) g 0 3 i W).toSection x)
  have hraise :=
    riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
      (I := I) (M := M) g 1
      (domDomCongrSection (I := I) g σ W) i x
  rw [show riemannianFiberNormSq (I := I) (M := M) g 1 (2 + i) x
      ((iteratedCovGrad (I := I) g 1 2 i
        (cometricRaiseSlot0Field (I := I) (M := M) g 1
          (domDomCongrSection (I := I) g σ W))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 0 (3 + i) x
        ((iteratedCovGrad (I := I) g 0 3 i
          (domDomCongrSection (I := I) g σ W)).toSection x) by
    simpa only [Nat.reduceAdd] using hraise]
  exact riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
    (I := I) (M := M) g σ W i x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem sharp_split
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    sharpFlatEndoCc (I := I) g₀ g₁ =
      endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) +
        endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
  rw [sharpFlatEndoCc_eq_endoSlotZeroCcTensor (I := I) (M := M) g₀ g₁,
    metricComparisonEndomorphismField_diff_split (I := I) (M := M) g₀ g₁,
    slotInsertEndoCc_add_local (I := I) (M := M) g₀ 0]

private theorem exists_sharpFlatEndoCc_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R : ℝ), 0 ≤ R →
        jet (I := I) (M := M) g₀ 0 2 3 P ≤ R ^ 2 →
        jet (I := I) (M := M) g₀ 1 1 3
          (sharpFlatEndoCc (I := I) g₀ g₁) ≤ (B R) ^ 2 := by
  classical
  obtain ⟨C, hC, hgrid⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨BD, hBD, hdiff⟩ :=
    h2_of_grid_low (I := I) (M := M) (r := 1) (s := 1)
      hDim g₀ C hC
  let Fix : SmoothCcTensor g₀ 1 1 :=
    endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)
  let QF : ℝ := jet (I := I) (M := M) g₀ 1 1 3 Fix
  have hQF : 0 ≤ QF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let AF : ℝ := Real.sqrt QF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hFix : jet (I := I) (M := M) g₀ 1 1 3 Fix ≤ AF ^ 2 := by
    change QF ≤ AF ^ 2
    rw [show AF ^ 2 = QF by simp only [AF, Real.sq_sqrt hQF]]
  let B : ℝ → ℝ := fun R => 2 * (BD R + AF)
  refine ⟨B, fun R hR =>
    mul_nonneg (by norm_num) (add_nonneg (hBD R hR) hAF), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R hR hP
  let Diff : SmoothCcTensor g₀ 1 1 :=
    endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
  have hDiff : jet (I := I) (M := M) g₀ 1 1 3 Diff ≤
      (BD R) ^ 2 := by
    refine hdiff P Diff R hR hP ?_
    intro i hi x
    have hraw := hgrid g₁ P htie hδ_le hδ_nonneg hbound i x
    have himem : i ∈ Finset.range (i + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_self i)
    have hsingle : lowJetGrid (I := I) (M := M) g₀ P i x ≤
        ∑ k ∈ Finset.range (i + 1),
          lowJetGrid (I := I) (M := M) g₀ P k x :=
      Finset.single_le_sum
        (f := fun k => lowJetGrid (I := I) (M := M) g₀ P k x)
        (fun k _ => low_grid_nonneg (I := I) (M := M) g₀ P k x) himem
    exact hraw.trans (mul_le_mul_of_nonneg_left hsingle (hC i))
  rw [sharp_split (I := I) (M := M) g₀ g₁]
  simpa only [B, Diff, Fix] using
    jet_add (I := I) (M := M) g₀ 1 1 3 Diff Fix
      (BD R) AF (hBD R hR) hAF hDiff hFix


private theorem psi_h2_tame
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        jet (I := I) (M := M) g₀ 0 2 3 P ≤ R ^ 2 →
        jet (I := I) (M := M) g₀ 0 2 4 P ≤ A ^ 2 →
        jet (I := I) (M := M) g₀ 1 2 3
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB) ≤
            (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨BP, hBP, hpb⟩ :=
    pbLow_h2 (I := I) (M := M) hDim g₀ gB
  obtain ⟨BS, hBS, hsharp⟩ :=
    exists_sharpFlatEndoCc_covariantJetNormSq_two_bound (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨C, hC, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 1 1 2
  let Fix : SmoothCcTensor g₀ 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB
  let QF : ℝ := jet (I := I) (M := M) g₀ 0 3 3 Fix
  have hQF : 0 ≤ QF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let AF : ℝ := Real.sqrt QF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hFix : jet (I := I) (M := M) g₀ 0 3 3 Fix ≤ AF ^ 2 := by
    change QF ≤ AF ^ 2
    rw [show AF ^ 2 = QF by simp only [AF, Real.sq_sqrt hQF]]
  let K0 : ℝ → ℝ := fun R => 4 * AF + 2 * BP R
  let K1 : ℝ → ℝ := fun _ => 16
  have hK0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K0 R := by
    intro R hR
    exact add_nonneg (mul_nonneg (by norm_num) hAF)
      (mul_nonneg (by norm_num) (hBP R hR))
  have hK1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ K1 R := by
    intro R hR
    norm_num [K1]
  let B0 : ℝ → ℝ := fun R => C * K0 R * BS R
  let B1 : ℝ → ℝ := fun R => C * K1 R * BS R
  refine ⟨B0, B1, fun R hR =>
    mul_nonneg (mul_nonneg hC (hK0 R hR)) (hBS R hR),
    fun R hR => mul_nonneg (mul_nonneg hC (hK1 R hR)) (hBS R hR), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  let Self : SmoothCcTensor g₀ 0 3 :=
    lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀
  let Pb : SmoothCcTensor g₀ 0 3 :=
    lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB
  have hSelf : jet (I := I) (M := M) g₀ 0 3 3 Self ≤
      (4 * A) ^ 2 := by
    simpa only [Self] using
      kappaSelf_h2 (I := I) (M := M) g₀ g₁ P htie A hP3
  have hPb : jet (I := I) (M := M) g₀ 0 3 3 Pb ≤
      (BP R) ^ 2 := by
    simpa only [Pb] using hpb P R hR hP2
  have hSub := jet_sub (I := I) (M := M) g₀ 0 3 3 Self Fix
    (4 * A) AF (mul_nonneg (by norm_num) hA) hAF hSelf hFix
  have hKapRaw := jet_add (I := I) (M := M) g₀ 0 3 3
    (Self - Fix) Pb (2 * (4 * A + AF)) (BP R)
    (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (by norm_num) hA) hAF))
    (hBP R hR) hSub hPb
  have hKap : jet (I := I) (M := M) g₀ 0 3 3
      (lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB) ≤
      (K0 R + K1 R * A) ^ 2 := by
    rw [lieCorrectionZeroKappa_eq_self_sub_connectionDifferenceLowered_add_pbLow
      (I := I) (M := M) g₀ g₁ gB P htie]
    convert hKapRaw using 1 ;
      simp only [K0, K1] ; ring
  let Raised : SmoothCcTensor g₀ 1 2 :=
    cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
      (domDomCongrSection (I := I) g₀ Geometry.Connection.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB))
  have hRaised : jet (I := I) (M := M) g₀ 1 2 3 Raised ≤
      (K0 R + K1 R * A) ^ 2 := by
    calc
      _ = jet (I := I) (M := M) g₀ 0 3 3
          (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB) := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa only [Raised] using
          raise_dom_normSq (I := I) (M := M) g₀ Geometry.Connection.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB) i
      _ = jet (I := I) (M := M) g₀ 0 3 3
          (lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [deTurckLieFirstOrderBackgroundLoweredConnectionDifference_eq_neg_lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB,
          iteratedCovGrad_neg, norm_neg]
      _ ≤ (K0 R + K1 R * A) ^ 2 := hKap
  have hSharp := hsharp g₁ P htie hδ_le hδ_nonneg hbound R hR hP2
  have hOut := happ Raised (sharpFlatEndoCc (I := I) g₀ g₁)
    (K0 R + K1 R * A) (BS R)
    (add_nonneg (hK0 R hR) (mul_nonneg (hK1 R hR) hA))
    (hBS R hR) hRaised hSharp
  have hdef : deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB =
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Raised
        (sharpFlatEndoCc (I := I) g₀ g₁) := by
    rfl
  rw [hdef]
  have hfactor : C * (K0 R + K1 R * A) * BS R =
      B0 R + B1 R * A := by
    simp only [B0, B1]
    ring
  rw [← hfactor]
  exact hOut


omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem traceHessian_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    traceHessianCoeff (I := I) (M := M) g₀ g₁ =
      lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 2 traceHessianSlotPerm := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [traceHessianCoeff_toSection, lieCorrectionZeroTr,
    reindexCoefficientInputSlots_toSection]
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlotsFiber_apply, traceHessianFib,
    ContinuousLinearMap.comp_apply, domDomCongrFib_apply]
  rfl

private theorem piece_h2_const
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
        (Ψ : SmoothCcTensor g₀ 1 2) (T Q : ℝ),
        0 ≤ T → 0 ≤ Q →
        jet (I := I) (M := M) g₀ 4 2 3
          (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ) ≤ T ^ 2 →
        jet (I := I) (M := M) g₀ 1 2 3 Ψ ≤ Q ^ 2 →
        jet (I := I) (M := M) g₀ 3 2 3
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ ρ Ψ) ≤
            (C * T *
              (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * Q)) ^ 2 := by
  classical
  obtain ⟨C, hC, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 3 4 2
  refine ⟨C, hC, ?_⟩
  intro g₁ σ ρ Ψ T Q hT hQ hTrace hΨ
  let S : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hSlot : jet (I := I) (M := M) g₀ 3 4 3
      (slotExtend (I := I) (M := M) g₀ 2 3
        (slotExtend (I := I) (M := M) g₀ 1 2 Ψ)) ≤
      (S * Q) ^ 2 := by
    simpa only [S, slotExtendIter, Nat.reduceAdd] using
      slotIter_h2b (I := I) (M := M) g₀ 1 2 2 Ψ Q hΨ
  have hApp := happ
    (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ)
    (slotExtend (I := I) (M := M) g₀ 2 3
      (slotExtend (I := I) (M := M) g₀ 1 2 Ψ))
    T (S * Q) hT (mul_nonneg hS hQ) hTrace hSlot
  calc
    _ = jet (I := I) (M := M) g₀ 3 2 3
        (ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
          (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ)
          (slotExtend (I := I) (M := M) g₀ 2 3
            (slotExtend (I := I) (M := M) g₀ 1 2 Ψ))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [deTurckLieTraceCoeffPiece, iteratedCovGrad_reindexCoefficientInputSlots,
        norm_reindexCoefficientInputSlots_eq]
    _ ≤ (C * T * (S * Q)) ^ 2 := hApp
    _ = (C * T *
        (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * Q)) ^ 2 := by
      rfl

theorem deTurckLieFirstOrder_h2_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
            (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨Bt, hBt, htrace⟩ :=
    trace2_h2 (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨Bc0, Bc1, hBc0, hBc1, hconn⟩ :=
    connLow_tame (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨Bp0, Bp1, hBp0, hBp1, hpsi⟩ :=
    psi_h2_tame (I := I) (M := M) hDim g₀ gB hδ₀
  obtain ⟨C, hC, hpiece⟩ :=
    piece_h2_const (I := I) (M := M) hDim g₀
  let S : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let FixCd : SmoothCcTensor g₀ 1 2 :=
    lieFirstOrderFixCd (I := I) (M := M) g₀ gB
  let QF : ℝ := jet (I := I) (M := M) g₀ 1 2 3 FixCd
  have hQF : 0 ≤ QF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let AF : ℝ := Real.sqrt QF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hFix : jet (I := I) (M := M) g₀ 1 2 3 FixCd ≤ AF ^ 2 := by
    change QF ≤ AF ^ 2
    rw [show AF ^ 2 = QF by simp only [AF, Real.sq_sqrt hQF]]
  let D0 : ℝ → ℝ := fun R => 2 * (Bc0 R + AF)
  let D1 : ℝ → ℝ := fun R => 2 * Bc1 R
  have hD0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D0 R := by
    intro R hR
    exact mul_nonneg (by norm_num) (add_nonneg (hBc0 R hR) hAF)
  have hD1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ D1 R := by
    intro R hR
    exact mul_nonneg (by norm_num) (hBc1 R hR)
  let C0 : ℝ → ℝ := fun R => C * Bt R * (S * Bc0 R)
  let C1 : ℝ → ℝ := fun R => C * Bt R * (S * Bc1 R)
  let P0 : ℝ → ℝ := fun R => C * Bt R * (S * Bp0 R)
  let P1 : ℝ → ℝ := fun R => C * Bt R * (S * Bp1 R)
  let G0 : ℝ → ℝ := fun R => C * Bt R * (S * D0 R)
  let G1 : ℝ → ℝ := fun R => C * Bt R * (S * D1 R)
  have hC0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ C0 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hBc0 R hR))
  have hC1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ C1 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hBc1 R hR))
  have hP0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ P0 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hBp0 R hR))
  have hP1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ P1 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hBp1 R hR))
  have hG0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ G0 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hD0 R hR))
  have hG1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ G1 R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hC (hBt R hR))
      (mul_nonneg hS (hD1 R hR))
  let B0 : ℝ → ℝ := fun R => 8 * G0 R + 746 * C0 R + 384 * P0 R
  let B1 : ℝ → ℝ := fun R => 8 * G1 R + 746 * C1 R + 384 * P1 R
  refine ⟨B0, B1, fun R hR => by
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (hG0 R hR))
        (mul_nonneg (by norm_num) (hC0 R hR)))
      (mul_nonneg (by norm_num) (hP0 R hR)), fun R hR => by
    exact add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (hG1 R hR))
        (mul_nonneg (by norm_num) (hC1 R hR)))
      (mul_nonneg (by norm_num) (hP1 R hR)), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  have hTraceH : jet (I := I) (M := M) g₀ 4 2 3
      (traceHessianCoeff (I := I) (M := M) g₀ g₁) ≤ (Bt R) ^ 2 := by
    rw [traceHessian_eq (I := I) (M := M) g₀ g₁]
    exact htrace g₁ P htie hδ_le hδ_nonneg hbound
      traceHessianSlotPerm R hR hP2
  have hTrace : ∀ σ : Equiv.Perm (Fin 4),
      jet (I := I) (M := M) g₀ 4 2 3
        (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ) ≤
          (Bt R) ^ 2 := by
    intro σ
    calc
      _ = jet (I := I) (M := M) g₀ 4 2 3
          (traceHessianCoeff (I := I) (M := M) g₀ g₁) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact lieFirstOrder_normSq_iteratedCovGrad_deTurckLieTraceCoeff_eq
          (I := I) (M := M) g₀ g₁ σ i
      _ ≤ (Bt R) ^ 2 := hTraceH
  let Qc : ℝ := Bc0 R + Bc1 R * A
  have hQc : 0 ≤ Qc :=
    add_nonneg (hBc0 R hR) (mul_nonneg (hBc1 R hR) hA)
  have hConnLow := hconn g₁ P htie hδ_le hδ_nonneg hbound
    R A hR hA hP2 hP3
  have hConn : jet (I := I) (M := M) g₀ 1 2 3
      (connectionDifferenceSection (I := I) g₁ g₀) ≤ Qc ^ 2 := by
    calc
      _ = jet (I := I) (M := M) g₀ 0 3 3
          (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [conn_norm_eq (I := I) (M := M) g₀ g₁ i]
      _ ≤ Qc ^ 2 := hConnLow
  let Qp : ℝ := Bp0 R + Bp1 R * A
  have hQp : 0 ≤ Qp :=
    add_nonneg (hBp0 R hR) (mul_nonneg (hBp1 R hR) hA)
  have hPsi : jet (I := I) (M := M) g₀ 1 2 3
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB) ≤ Qp ^ 2 :=
    hpsi g₁ P htie hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  let Qg : ℝ := D0 R + D1 R * A
  have hQg : 0 ≤ Qg :=
    add_nonneg (hD0 R hR) (mul_nonneg (hD1 R hR) hA)
  have hBackgroundRaw := jet_add (I := I) (M := M) g₀ 1 2 3
    (connectionDifferenceSection (I := I) g₁ g₀) FixCd Qc AF
    hQc hAF hConn hFix
  have hBackground : jet (I := I) (M := M) g₀ 1 2 3
      (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ gB) ≤ Qg ^ 2 := by
    rw [lieFirstOrder_connectionDifferenceBackground_decomp (I := I) (M := M) g₀ g₁ gB]
    convert hBackgroundRaw using 1 ; simp only [Qg, D0, D1, Qc] ; ring
  let Ac : ℝ := C0 R + C1 R * A
  let Ap : ℝ := P0 R + P1 R * A
  let Ag : ℝ := G0 R + G1 R * A
  have hAc : 0 ≤ Ac :=
    add_nonneg (hC0 R hR) (mul_nonneg (hC1 R hR) hA)
  have hAp : 0 ≤ Ap :=
    add_nonneg (hP0 R hR) (mul_nonneg (hP1 R hR) hA)
  have hAg : 0 ≤ Ag :=
    add_nonneg (hG0 R hR) (mul_nonneg (hG1 R hR) hA)
  have hPc : ∀ (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      jet (I := I) (M := M) g₀ 3 2 3
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ ρ
          (connectionDifferenceSection (I := I) g₁ g₀)) ≤ Ac ^ 2 := by
    intro σ ρ
    have h := hpiece g₁ σ ρ (connectionDifferenceSection (I := I) g₁ g₀)
      (Bt R) Qc (hBt R hR) hQc (hTrace σ) hConn
    convert h using 1 ; simp only [Ac, C0, C1, S, Qc] ; ring
  have hPp : ∀ (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      jet (I := I) (M := M) g₀ 3 2 3
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ ρ
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB)) ≤ Ap ^ 2 := by
    intro σ ρ
    have h := hpiece g₁ σ ρ
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB)
      (Bt R) Qp (hBt R hR) hQp (hTrace σ) hPsi
    convert h using 1 ; simp only [Ap, P0, P1, S, Qp] ; ring
  have hPg : ∀ (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      jet (I := I) (M := M) g₀ 3 2 3
        (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ ρ
          (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ gB)) ≤ Ag ^ 2 := by
    intro σ ρ
    have h := hpiece g₁ σ ρ
      (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ gB)
      (Bt R) Qg (hBt R hR) hQg (hTrace σ) hBackground
    convert h using 1 ; simp only [Ag, G0, G1, S, Qg] ; ring
  let Z0 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Analysis.Spectral.ricciQuadraticPermutationSwapBlocks Geometry.Connection.connectionDifferenceLowOrderPermutation
      (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ gB)
  let Z1 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA
      (Equiv.refl (Fin 3)) (connectionDifferenceSection (I := I) g₁ g₀)
  let Z2 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA
      (Equiv.refl (Fin 3))
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB)
  let Z3 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Analysis.Spectral.ricciQuadraticPermutationSwapBlocks
      (Equiv.refl (Fin 3)) (connectionDifferenceSection (I := I) g₁ g₀)
  let Z4 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD Geometry.Connection.connectionDifferenceLowOrderPermutation
      (connectionDifferenceSection (I := I) g₁ g₀)
  let Z5 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4))
      Analysis.Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm (connectionDifferenceSection (I := I) g₁ g₀)
  let Z6 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Analysis.Parabolic.TensorSpectral.fourTraceSwap13Perm
      (Equiv.refl (Fin 3)) (connectionDifferenceSection (I := I) g₁ g₀)
  let Z7 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap
      (Equiv.refl (Fin 3)) (connectionDifferenceSection (I := I) g₁ g₀)
  let Z8 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap
      (Equiv.refl (Fin 3))
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ gB)
  let Z9 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Analysis.Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo
      (Equiv.refl (Fin 3)) (connectionDifferenceSection (I := I) g₁ g₀)
  let Z10 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap Geometry.Connection.connectionDifferenceLowOrderPermutation
      (connectionDifferenceSection (I := I) g₁ g₀)
  let Z11 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Analysis.Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
      (connectionDifferenceSection (I := I) g₁ g₀)
  let Z12 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Analysis.Parabolic.TensorSpectral.fourTraceCyclePerm123
      (Equiv.refl (Fin 3)) (connectionDifferenceSection (I := I) g₁ g₀)
  let Z13 : SmoothCcTensor g₀ 3 2 :=
    deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4))
      Geometry.Connection.connectionDifferenceLowOrderPermutation (connectionDifferenceSection (I := I) g₁ g₀)
  have hZ0 : jet (I := I) (M := M) g₀ 3 2 3 Z0 ≤ Ag ^ 2 :=
    hPg Analysis.Spectral.ricciQuadraticPermutationSwapBlocks Geometry.Connection.connectionDifferenceLowOrderPermutation
  have hZ1 : jet (I := I) (M := M) g₀ 3 2 3 Z1 ≤ Ac ^ 2 :=
    hPc lieFirstOrderSigmaA (Equiv.refl (Fin 3))
  have hZ2 : jet (I := I) (M := M) g₀ 3 2 3 Z2 ≤ Ap ^ 2 :=
    hPp lieFirstOrderSigmaA (Equiv.refl (Fin 3))
  have hZ3 : jet (I := I) (M := M) g₀ 3 2 3 Z3 ≤ Ac ^ 2 :=
    hPc Analysis.Spectral.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
  have hZ4 : jet (I := I) (M := M) g₀ 3 2 3 Z4 ≤ Ac ^ 2 :=
    hPc lieFirstOrderSigmaD Geometry.Connection.connectionDifferenceLowOrderPermutation
  have hZ5 : jet (I := I) (M := M) g₀ 3 2 3 Z5 ≤ Ac ^ 2 :=
    hPc (Equiv.refl (Fin 4)) Analysis.Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
  have hZ6 : jet (I := I) (M := M) g₀ 3 2 3 Z6 ≤ Ac ^ 2 :=
    hPc Analysis.Parabolic.TensorSpectral.fourTraceSwap13Perm (Equiv.refl (Fin 3))
  have hZ7 : jet (I := I) (M := M) g₀ 3 2 3 Z7 ≤ Ac ^ 2 :=
    hPc lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
  have hZ8 : jet (I := I) (M := M) g₀ 3 2 3 Z8 ≤ Ap ^ 2 :=
    hPp lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
  have hZ9 : jet (I := I) (M := M) g₀ 3 2 3 Z9 ≤ Ac ^ 2 :=
    hPc Analysis.Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
  have hZ10 : jet (I := I) (M := M) g₀ 3 2 3 Z10 ≤ Ac ^ 2 :=
    hPc lieFirstOrderSigmaDSwap Geometry.Connection.connectionDifferenceLowOrderPermutation
  have hZ11 : jet (I := I) (M := M) g₀ 3 2 3 Z11 ≤ Ac ^ 2 :=
    hPc lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Analysis.Parabolic.TensorSpectral.deTurckLieFirstOrderKoszulMidPerm
  have hZ12 : jet (I := I) (M := M) g₀ 3 2 3 Z12 ≤ Ac ^ 2 :=
    hPc Analysis.Parabolic.TensorSpectral.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
  have hZ13 : jet (I := I) (M := M) g₀ 3 2 3 Z13 ≤ Ac ^ 2 :=
    hPc (Equiv.refl (Fin 4)) Geometry.Connection.connectionDifferenceLowOrderPermutation
  let Q2 : ℝ := 2 * (Ac + Ap)
  let Q3 : ℝ := 2 * (Q2 + Ac)
  let Q4 : ℝ := 2 * (Q3 + Ac)
  let Q5 : ℝ := 2 * (Q4 + Ac)
  let Q6 : ℝ := 2 * (Q5 + Ac)
  have hQ2 : 0 ≤ Q2 := mul_nonneg (by norm_num) (add_nonneg hAc hAp)
  have hQ3 : 0 ≤ Q3 := mul_nonneg (by norm_num) (add_nonneg hQ2 hAc)
  have hQ4 : 0 ≤ Q4 := mul_nonneg (by norm_num) (add_nonneg hQ3 hAc)
  have hQ5 : 0 ≤ Q5 := mul_nonneg (by norm_num) (add_nonneg hQ4 hAc)
  have hQ6 : 0 ≤ Q6 := mul_nonneg (by norm_num) (add_nonneg hQ5 hAc)
  have hB12 := jet_add (I := I) (M := M) g₀ 3 2 3 Z1 Z2
    Ac Ap hAc hAp hZ1 hZ2
  have hB123 := jet_sub (I := I) (M := M) g₀ 3 2 3 (Z1 + Z2) Z3
    Q2 Ac hQ2 hAc (by simpa only [Q2] using hB12) hZ3
  have hB1234 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z1 + Z2 - Z3) Z4 Q3 Ac hQ3 hAc
    (by simpa only [Q3] using hB123) hZ4
  have hB12345 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z1 + Z2 - Z3 - Z4) Z5 Q4 Ac hQ4 hAc
    (by simpa only [Q4] using hB1234) hZ5
  have hBlock1 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z1 + Z2 - Z3 - Z4 - Z5) Z6 Q5 Ac hQ5 hAc
    (by simpa only [Q5] using hB12345) hZ6
  have hB78 := jet_add (I := I) (M := M) g₀ 3 2 3 Z7 Z8
    Ac Ap hAc hAp hZ7 hZ8
  have hB789 := jet_sub (I := I) (M := M) g₀ 3 2 3 (Z7 + Z8) Z9
    Q2 Ac hQ2 hAc (by simpa only [Q2] using hB78) hZ9
  have hB78910 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z7 + Z8 - Z9) Z10 Q3 Ac hQ3 hAc
    (by simpa only [Q3] using hB789) hZ10
  have hB7891011 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z7 + Z8 - Z9 - Z10) Z11 Q4 Ac hQ4 hAc
    (by simpa only [Q4] using hB78910) hZ11
  have hBlock2 := jet_sub (I := I) (M := M) g₀ 3 2 3
    (Z7 + Z8 - Z9 - Z10 - Z11) Z12 Q5 Ac hQ5 hAc
    (by simpa only [Q5] using hB7891011) hZ12
  let Q7 : ℝ := 2 * (Ag + Q6)
  let Q8 : ℝ := 2 * (Q7 + Q6)
  let Q9 : ℝ := 2 * (Q8 + Ac)
  have hQ7 : 0 ≤ Q7 := mul_nonneg (by norm_num) (add_nonneg hAg hQ6)
  have hQ8 : 0 ≤ Q8 := mul_nonneg (by norm_num) (add_nonneg hQ7 hQ6)
  have hQ9 : 0 ≤ Q9 := mul_nonneg (by norm_num) (add_nonneg hQ8 hAc)
  have hOuter1 := jet_add (I := I) (M := M) g₀ 3 2 3 Z0
    (Z1 + Z2 - Z3 - Z4 - Z5 - Z6) Ag Q6 hAg hQ6 hZ0
    (by simpa only [Q6] using hBlock1)
  have hOuter2 := jet_add (I := I) (M := M) g₀ 3 2 3
    (Z0 + (Z1 + Z2 - Z3 - Z4 - Z5 - Z6))
    (Z7 + Z8 - Z9 - Z10 - Z11 - Z12) Q7 Q6 hQ7 hQ6
    (by simpa only [Q7] using hOuter1)
    (by simpa only [Q6] using hBlock2)
  have hAll := jet_add (I := I) (M := M) g₀ 3 2 3
    (Z0 + (Z1 + Z2 - Z3 - Z4 - Z5 - Z6) +
      (Z7 + Z8 - Z9 - Z10 - Z11 - Z12)) Z13
    Q8 Ac hQ8 hAc (by simpa only [Q8] using hOuter2) hZ13
  rw [deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum
    (I := I) (M := M) g₀ g₁ gB]
  change jet (I := I) (M := M) g₀ 3 2 3
      (Z0 + (Z1 + Z2 - Z3 - Z4 - Z5 - Z6) +
        (Z7 + Z8 - Z9 - Z10 - Z11 - Z12) + Z13) ≤
    (B0 R + B1 R * A) ^ 2
  have hfactor : Q9 = B0 R + B1 R * A := by
    simp only [Q9, Q8, Q7, Q6, Q5, Q4, Q3, Q2,
      Ac, Ap, Ag, B0, B1]
    ring
  rw [← hfactor]
  simpa only [Q9] using hAll


theorem deTurckLieFirstOrder_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 3 2 i
            (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤
          (B A) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, htame⟩ :=
    deTurckLieFirstOrder_h2_tame_bound (I := I) (M := M) hDim g₀ gB hδ₀
  let B : ℝ → ℝ := fun A => B0 A + B1 A * A
  refine ⟨B, fun A hA =>
    add_nonneg (hB0 A hA) (mul_nonneg (hB1 A hA) hA), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound A hA hP3
  have hP2 : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega))
      (fun j _ _ => sq_nonneg _)).trans hP3
  simpa only [B] using htame g₁ P htie hδ_le hδ_nonneg hbound
    A A hA hA hP2 hP3
end DifferentialGeometry.Analysis.Sobolev

end
