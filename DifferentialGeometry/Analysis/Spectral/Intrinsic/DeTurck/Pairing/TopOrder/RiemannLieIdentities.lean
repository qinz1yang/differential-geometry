module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.Decomposition

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.TensorMetric (
  riemannianFiberNormSq)

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannTopOrderPairing_cancellation
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (C₀ : SmoothCcTensor g 2 2) (C₂ : SmoothCcTensor g 4 2)
    (hdecomposition :
      operatorFieldApply (I := I) (M := M) g 2 2
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g gm) W =
        operatorFieldApply (I := I) (M := M) g 2 2 C₀ W +
          operatorFieldApply (I := I) (M := M) g 4 2 C₂
            (iteratedCovGrad (I := I) g 0 2 2 W)) :
    (-2 : Real) • operatorFieldApply (I := I) (M := M) g 2 2
        (ricciPalatiniHalfCoefficient (I := I) (M := M) g gm) W +
      (operatorFieldApply (I := I) (M := M) g 2 2 C₀ W +
        operatorFieldApply (I := I) (M := M) g 4 2 C₂
          (iteratedCovGrad (I := I) g 0 2 2 W)) =
      (-2 : Real) • operatorFieldApply (I := I) (M := M) g 2 2
        (linearizedRicciConnectionDifferenceOrder0CoeffField
          (I := I) (M := M) g gm) W := by
  rw [← hdecomposition]
  simp only [ricciPalatiniHalfCoefficient, operatorFieldApplication_add_left, operatorFieldApplication_smul_left]
  module

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
theorem deTurckLieTopOrderPairing_inner
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) :
    (⟪T, operatorFieldApply (I := I) (M := M) g 2 2
        (deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ
          q epsilon s) T⟫_ℝ : Real) =
      ⟪deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ q epsilon s,
        iteratedCovGrad (I := I) g 0 2 2 T⟫_ℝ := by
  rw [deTurckLieTopOrderPairingFamily, deTurckLieTopOrderPairingAdjoint,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [operatorFieldApplication_add_left, operatorFieldApplication_smul_left,
    inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  simp_rw [topOrderPairing_inner (I := I) (M := M) g]

omit [BoundarylessManifold I M] in
theorem deTurckLieTopOrderPairing_green
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) :
    (⟪T, operatorFieldApply (I := I) (M := M) g 2 2
        (deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ
          q epsilon s) T⟫_ℝ : Real) =
      -⟪covDivergence (I := I) (M := M) g 3
          (deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
            q epsilon s),
        iteratedCovGrad (I := I) g 0 2 1 T⟫_ℝ := by
  let P : SmoothCcTensor g 0 4 :=
    deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ q epsilon s
  let T₁ : SmoothCcTensor g 0 3 := iteratedCovGrad (I := I) g 0 2 1 T
  have hjet : iteratedCovGrad (I := I) g 0 2 2 T =
      covGrad (I := I) (M := M) g 0 3 T₁ := by
    dsimp only [T₁]
    exact (iteratedCovGrad_succ g 0 2 1 T).symm
  have hgreen :
      (⟪covGrad (I := I) (M := M) g 0 3 T₁, P⟫_ℝ : Real) =
        -⟪T₁, covDivergence (I := I) (M := M) g 3 P⟫_ℝ := by
    rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
    exact tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence
      (I := I) (M := M) g 3 T₁ P
  calc
    (⟪T, operatorFieldApply (I := I) (M := M) g 2 2
        (deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ
          q epsilon s) T⟫_ℝ : Real) =
        ⟪P, iteratedCovGrad (I := I) g 0 2 2 T⟫_ℝ := by
      exact deTurckLieTopOrderPairing_inner (I := I) (M := M) g T hdelta hdeltaZ
        q epsilon s
    _ = ⟪covGrad (I := I) (M := M) g 0 3 T₁, P⟫_ℝ := by
      rw [hjet, real_inner_comm]
    _ = -⟪T₁, covDivergence (I := I) (M := M) g 3 P⟫_ℝ := hgreen
    _ = -⟪covDivergence (I := I) (M := M) g 3 P, T₁⟫_ℝ := by
      rw [real_inner_comm]

theorem exists_deTurckLie_top_order_pairing_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (hWsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g W x v w =
        smoothCcTensorBilinForm (I := I) g W x w v)
    {delta : Real} (hdelta_nn : 0 ≤ delta) (hdelta_half : delta ≤ 1 / 2)
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g W) delta) :
    ∃ B₀ : Real, 0 ≤ B₀ ∧
      ∃ (C₀ : Real → SmoothCcTensor g 2 2)
        (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real),
        (∀ i, |epsilon i| ≤ 1) ∧
        (∀ s ∈ Set.Icc (0 : Real) 1,
          metricDependentLowOrderAction (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg W =
            (-2 : Real) • operatorFieldApply (I := I) (M := M) g 2 2
                (linearizedRicciConnectionDifferenceOrder0CoeffField
                  (I := I) (M := M) g
                  (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s)) W +
              operatorFieldApply (I := I) (M := M) g 2 2 (C₀ s) W +
              operatorFieldApply (I := I) (M := M) g 2 2
                (ricciPalatiniZeroOrderContraction (I := I) (M := M) g
                  (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg) W +
              operatorFieldApply (I := I) (M := M) g 3 2
                (metricDependentFirstOrderCoefficient (I := I) (M := M) g
                  (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg)
                (iteratedCovGrad (I := I) g 0 2 1 W) +
              operatorFieldApply (I := I) (M := M) g 2 2
                (deTurckLieTopOrderPairingFamily (I := I) (M := M) g W hdelta
                  (metricPerturbation_zero_bound_at (I := I) (M := M) g hdelta_nn)
                  q epsilon s) W) ∧
        (∀ s ∈ Set.Icc (0 : Real) 1, ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 2 x
            ((C₀ s).toSection x) ≤ B₀ ^ 2) := by
  classical
  let a : Nat := 2 * Module.finrank Real E + 10
  let R : Real := ∑ j ∈ Finset.range (a + 3),
    ‖iteratedCovGrad (I := I) g 0 2 j W‖
  have ha : 2 * Module.finrank Real E + 10 ≤ a := by rfl
  have hR : 0 ≤ R :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hball : ∀ j : Nat, j ≤ a + 2 →
      ‖iteratedCovGrad (I := I) g 0 2 j W‖ ≤ R := by
    intro j hj
    exact Finset.single_le_sum
      (f := fun k => ‖iteratedCovGrad (I := I) g 0 2 k W‖)
      (fun k _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hhalf_lt : (1 / 2 : Real) < 1 := by norm_num
  have hdelta_lt : delta < 1 := lt_of_le_of_lt hdelta_half hhalf_lt
  let hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta :=
    metricPerturbation_zero_bound_at (I := I) (M := M) g hdelta_nn
  obtain ⟨LambdaD, hLambdaD, KD, hKD, q, epsilon, hepsilon, hDmain⟩ :=
    exists_deTurckLieCovariantDerivativeTerm_decomposition_identity_with_bounds (I := I) (M := M)
      g g_bg a ha hR hhalf_lt
  obtain ⟨C0D, hjD, hidD, hsupD, henvD⟩ :=
    hDmain W hWsymm hdelta_half hdelta hdeltaZ hball
  have hnormal : ∀ s ∈ Set.Icc (0 : Real) 1,
      metricDependentLowOrderAction (I := I) (M := M) g
          (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg W =
        (-2 : Real) • operatorFieldApply (I := I) (M := M) g 2 2
            (linearizedRicciConnectionDifferenceOrder0CoeffField
              (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s)) W +
          operatorFieldApply (I := I) (M := M) g 2 2 (C0D s) W +
          operatorFieldApply (I := I) (M := M) g 2 2
            (ricciPalatiniZeroOrderContraction (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg) W +
          operatorFieldApply (I := I) (M := M) g 3 2
            (metricDependentFirstOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg)
            (iteratedCovGrad (I := I) g 0 2 1 W) +
          operatorFieldApply (I := I) (M := M) g 2 2
            (deTurckLieTopOrderPairingFamily (I := I) (M := M) g W hdelta hdeltaZ
              q epsilon s) W := by
    intro s hs
    have hmetric := metricComparisonEndomorphism_pairing_balance (I := I) (M := M)
      g W hdelta_lt hdelta hdeltaZ hs
    have hlie := hidD s hs
    simp only [iteratedCovGrad_zero] at hlie
    have hlieApply := deTurckLieTopOrderPairing_apply (I := I) (M := M)
      g W hdelta hdeltaZ q epsilon s
    rw [hmetric]
    simp only [metricDependentLowOrderAction, firstOrderCoefficientAction, metricDependentZeroOrderCoefficient,
      deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm,
      operatorFieldApplication_add_left, operatorFieldApplication_sub_left, operatorFieldApplication_smul_left]
    rw [hlie, ← hlieApply]
    simp only [ricciPalatiniZeroOrderContraction, operatorFieldApplication_add_left, operatorFieldApplication_sub_left]
    module
  refine ⟨LambdaD, hLambdaD, C0D, q, epsilon, hepsilon, hnormal, ?_⟩
  exact hsupD

end Spectral
end Analysis
end DifferentialGeometry

end
