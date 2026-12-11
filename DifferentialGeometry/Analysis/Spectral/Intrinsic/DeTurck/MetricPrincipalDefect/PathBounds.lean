module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Coefficient.DimensionBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.CoefficientBounds

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Topology DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg
    riemannianFiberNormSq_sub_le)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Coefficient
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Operator.Tensor
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis (norm_sq_add_le norm_sq_sub_le)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem exists_principalDefect_path_bound_h2
    (gBase : SmoothRiemannianMetric I M)
    {_Λ : ℝ}
    (hinv2 : ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g _Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase _Λ) →
        ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M),
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 2 2 x
                ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x) ≤
              (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2) ∧
            (∑ j ∈ Finset.range 3,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
              (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g _Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase _Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          {δ : ℝ} (_hδ_lt : δ < 1)
          (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound g (ccTensorBilinSymm (I := I) g T) δ)
          {δ' : ℝ} (_hδ'_lt : δ' < 1)
          (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound g (ccTensorBilinSymm (I := I) g T') δ')
          {R : ℝ}, 0 ≤ R → R ≤ ρ →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g 4 2 x
                  ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
                (C * R) ^ 2) ∧
              (∑ i ∈ Finset.range 3,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
                  (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)‖ ^ 2) ≤
                (C * R) ^ 2 := by
  classical
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ := hinv2
  let CTH : ℕ → ℝ := pccJetC (E := E)
  let CR : ℕ → ℝ := ricciJetC (E := E)
  let DTH : ℕ → ℝ := pccJetC (E := E)
  let DR : ℕ → ℝ := ricciJetC (E := E)
  let Kpt : ℝ := 8 * CTH 0 + 8 * CR 0
  let Kjet : ℝ := 8 * (∑ i ∈ Finset.range 3, DTH i) +
    8 * (∑ i ∈ Finset.range 3, DR i)
  let K : ℝ := Kpt + Kjet
  let C : ℝ := Real.sqrt K * Cinv
  have hCTH_nn : ∀ i, 0 ≤ CTH i := by
    intro i
    exact pccJetC_nonneg (E := E) i
  have hCR_nn : ∀ i, 0 ≤ CR i := by
    intro i
    exact ricciJetC_nonneg (E := E) i
  have hDTH_nn : ∀ i, 0 ≤ DTH i := by
    intro i
    exact pccJetC_nonneg (E := E) i
  have hDR_nn : ∀ i, 0 ≤ DR i := by
    intro i
    exact ricciJetC_nonneg (E := E) i
  have hKpt : 0 ≤ Kpt := by
    dsimp only [Kpt]
    exact add_nonneg (mul_nonneg (by norm_num) (hCTH_nn 0))
      (mul_nonneg (by norm_num) (hCR_nn 0))
  have hKjet : 0 ≤ Kjet := by
    dsimp only [Kjet]
    exact add_nonneg
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hDTH_nn i))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hDR_nn i))
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact add_nonneg hKpt hKjet
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (Real.sqrt_nonneg K) hCinv
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro g hEq hjet T T' δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT' s hs0 hs1
  have hCTH : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
            (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g₁ -
              Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g)).toSection x) ≤
        CTH i * ∑ j ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g 2 (2 + j) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
              (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)).toSection x) := by
    intro g₁ i x
    exact trace_riemannianFiberNormSq_le (I := I) (M := M) g g₁ i x
  have hCR : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g₁ -
              Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g)).toSection x) ≤
        CR i * ∑ j ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g 2 (2 + j) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
              (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)).toSection x) := by
    intro g₁ i x
    exact ricci_riemannianFiberNormSq_le (I := I) (M := M) g g₁ i x
  have hDTH : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
          (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g₁ -
            Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g)‖ ^ 2 ≤
        DTH i * ∑ j ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
    intro g₁ i
    exact trace_l2_le (I := I) (M := M) g g₁ i
  have hDR : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g₁ -
            Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g)‖ ^ 2 ≤
        DR i * ∑ j ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
    intro g₁ i
    exact ricci_l2_le (I := I) (M := M) g g₁ i
  let P : SmoothCcTensor g 0 2 := convexPerturbation (I := I) g T T' s
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g T T' hδ hδ' s
  have hP : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ R := by
    exact convexPerturbation_hsNorm_le (I := I) (M := M) g T T' hs0 hs1 hT hT'
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt ⟨hs0, hs1⟩
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    exact metricPerturbationPath_inner_of_mem
      (I := I) g T T' hδ hδ' hs_mem y v w
  obtain ⟨hinv_pt, hinv_jet⟩ :=
    hinv g hEq hjet P g₁ (hP.trans hRρ) htie
  have hinv_scale :
      (Cinv * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖) ^ 2 ≤
        (Cinv * R) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hCinv (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hP hCinv) 2
  have hinv_jet_R : (∑ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
        (Cinv * R) ^ 2 := hinv_jet.trans hinv_scale
  let DTHs : SmoothCcTensor g 4 2 :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g₁ -
      Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g
  let DRs : SmoothCcTensor g 4 2 :=
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g₁ -
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g
  let Dev : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g₁ -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let ρA : Equiv.Perm (Fin 4) :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermA
  let ρAT : Equiv.Perm (Fin 4) :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose
  have hdev_eq : Dev =
      reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
        reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT -
          (DRs + DRs) := by
    dsimp [Dev, DTHs, DRs]
    rw [deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g g₁,
      deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g g,
      reindexCoefficientInputSlots_sub g _ _ ρA,
      reindexCoefficientInputSlots_sub g _ _ ρAT]
    abel
  have htarget : (C * R) ^ 2 = K * (Cinv * R) ^ 2 := by
    dsimp only [C]
    rw [mul_assoc, mul_pow, Real.sq_sqrt hK]
  refine ⟨?_, ?_⟩
  · intro x
    let Ks : ℝ := riemannianFiberNormSq (I := I) (M := M) g 2 2 x
      ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x)
    have hKs : Ks ≤ (Cinv * R) ^ 2 := (hinv_pt x).trans hinv_scale
    have hKs_nn : 0 ≤ Ks := by
      dsimp [Ks]
      exact riemannianFiberNormSq_nonneg (I := I) (M := M) g 2 2 x _
    have hTH0 : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (DTHs.toSection x) ≤ CTH 0 * Ks := by
      simpa [DTHs, Ks] using hCTH g₁ 0 x
    have hR0 : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (DRs.toSection x) ≤ CR 0 * Ks := by
      simpa [DRs, Ks] using hCR g₁ 0 x
    have hAr : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x (DTHs.toSection x) := by
      rw [reindexCoefficientInputSlots_toSection]
      exact Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
        (I := I) (M := M) g 4 2 x ρA
          (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from DTHs.toSection x)
    have hATr : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x (DTHs.toSection x) := by
      rw [reindexCoefficientInputSlots_toSection]
      exact Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
        (I := I) (M := M) g 4 2 x ρAT
          (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from DTHs.toSection x)
    have h0 : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (Dev.toSection x) ≤
          4 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA).toSection x) +
          4 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT).toSection x) +
          8 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            (DRs.toSection x) := by
      rw [hdev_eq]
      simp only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
        SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
      have hsub := riemannianFiberNormSq_sub_le (I := I) (M := M) g 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA).toSection x +
          (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT).toSection x)
        (DRs.toSection x + DRs.toSection x)
      have hadd1 := riemannianFiberNormSq_add_le (I := I) (M := M) g 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA).toSection x)
        ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT).toSection x)
      have hadd2 := riemannianFiberNormSq_add_le (I := I) (M := M) g 4 2 x
        (DRs.toSection x) (DRs.toSection x)
      linarith only [hsub, hadd1, hadd2]
    rw [hAr, hATr] at h0
    have hraw : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (Dev.toSection x) ≤ Kpt * (Cinv * R) ^ 2 := by
      calc
        _ ≤ 8 * (CTH 0 * Ks) + 8 * (CR 0 * Ks) := by
          linarith only [h0, hTH0, hR0]
        _ = Kpt * Ks := by dsimp only [Kpt]; ring
        _ ≤ Kpt * (Cinv * R) ^ 2 := mul_le_mul_of_nonneg_left hKs hKpt
    rw [htarget]
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (show Kpt ≤ K from le_add_of_nonneg_right hKjet) (sq_nonneg _))
  · have hDTHsum : (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) ≤
        (∑ i ∈ Finset.range 3, DTH i) * (Cinv * R) ^ 2 := by
      calc
        (∑ i ∈ Finset.range 3, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2)
            ≤ ∑ i ∈ Finset.range 3, DTH i * (Cinv * R) ^ 2 := by
              apply Finset.sum_le_sum
              intro i hi
              have hi3 : i < 3 := Finset.mem_range.mp hi
              have hwindow : (∑ j ∈ Finset.range (i + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                    (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
                  ∑ j ∈ Finset.range 3,
                    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                      (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by omega)) (fun j _ _ => sq_nonneg _)
              have hcoeff :
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2 ≤
                    DTH i * ∑ j ∈ Finset.range (i + 1),
                      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                        (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
                exact hDTH g₁ i
              exact hcoeff.trans
                (mul_le_mul_of_nonneg_left (hwindow.trans hinv_jet_R) (hDTH_nn i))
        _ = (∑ i ∈ Finset.range 3, DTH i) * (Cinv * R) ^ 2 := by
              rw [Finset.sum_mul]
    have hDRsum : (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) ≤
        (∑ i ∈ Finset.range 3, DR i) * (Cinv * R) ^ 2 := by
      calc
        (∑ i ∈ Finset.range 3, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2)
            ≤ ∑ i ∈ Finset.range 3, DR i * (Cinv * R) ^ 2 := by
              apply Finset.sum_le_sum
              intro i hi
              have hi3 : i < 3 := Finset.mem_range.mp hi
              have hwindow : (∑ j ∈ Finset.range (i + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                    (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
                  ∑ j ∈ Finset.range 3,
                    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                      (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by omega)) (fun j _ _ => sq_nonneg _)
              have hcoeff :
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2 ≤
                    DR i * ∑ j ∈ Finset.range (i + 1),
                      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                        (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
                exact hDR g₁ i
              exact hcoeff.trans
                (mul_le_mul_of_nonneg_left (hwindow.trans hinv_jet_R) (hDR_nn i))
        _ = (∑ i ∈ Finset.range 3, DR i) * (Cinv * R) ^ 2 := by
              rw [Finset.sum_mul]
    have hdev_sum : (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2) ≤
        8 * (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) +
        8 * (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
      have hsub : (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2) ≤
          2 * (∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
              (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
                reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) +
          2 * (∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) := by
        calc
          (∑ i ∈ Finset.range 3, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2)
              ≤ ∑ i ∈ Finset.range 3,
                (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
                    (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
                      reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2 +
                  2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) := by
                    apply Finset.sum_le_sum
                    intro i hi
                    rw [hdev_eq, iteratedCovGrad_sub]
                    exact norm_sq_sub_le _ _
          _ = 2 * (∑ i ∈ Finset.range 3,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
                  (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
                    reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) +
              2 * (∑ i ∈ Finset.range 3,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      have hAB : (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
            (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
              reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) ≤
          4 * (∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) := by
        calc
          _ ≤ ∑ i ∈ Finset.range 3,
              (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
                  (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA)‖ ^ 2 +
                2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
                  (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  rw [iteratedCovGrad_add]
                  exact norm_sq_add_le _ _
          _ = 4 * (∑ i ∈ Finset.range 3,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                simp only [norm_sq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g 4 2]
                ring
      have hCC : (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) ≤
          4 * (∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
        calc
          _ ≤ ∑ i ∈ Finset.range 3,
              (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2 +
                2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  rw [iteratedCovGrad_add]
                  exact norm_sq_add_le _ _
          _ = 4 * (∑ i ∈ Finset.range 3,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i hi
                ring
      linarith only [hsub, hAB, hCC]
    have hraw : (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2) ≤
        Kjet * (Cinv * R) ^ 2 := by
      calc
        _ ≤ 8 * (∑ i ∈ Finset.range 3,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) +
            8 * (∑ i ∈ Finset.range 3,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := hdev_sum
        _ ≤ 8 * ((∑ i ∈ Finset.range 3, DTH i) * (Cinv * R) ^ 2) +
            8 * ((∑ i ∈ Finset.range 3, DR i) * (Cinv * R) ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hDTHsum (by norm_num))
            (mul_le_mul_of_nonneg_left hDRsum (by norm_num))
        _ = Kjet * (Cinv * R) ^ 2 := by dsimp only [Kjet]; ring
    rw [htarget]
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (show Kjet ≤ K from le_add_of_nonneg_left hKpt) (sq_nonneg _))

private theorem exists_principalDefect_path_bound_h3
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ}
    (hinv2 : ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M),
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 2 2 x
                ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x) ≤
              (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2) ∧
            (∑ j ∈ Finset.range 3,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
              (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2)
    (hinv3 : ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M),
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 2 2 x
                ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x) ≤
              (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2) ∧
            (∑ j ∈ Finset.range 4,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
              (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          {δ : ℝ} (_hδ_lt : δ < 1)
          (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound g (ccTensorBilinSymm (I := I) g T) δ)
          {δ' : ℝ} (_hδ'_lt : δ' < 1)
          (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound g (ccTensorBilinSymm (I := I) g T') δ')
          {R : ℝ}, 0 ≤ R → R ≤ ρ →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g 4 2 x
                  ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
                (C * R) ^ 2) ∧
              (∑ i ∈ Finset.range 4,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
                  (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)‖ ^ 2) ≤
                (C *
                  (‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
                    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖)) ^ 2 := by
  classical
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, hphi₂⟩ :=
    exists_principalDefect_path_bound_h2 (I := I) (M := M) gBase hinv2
  obtain ⟨ρ₃, Cinv, hρ₃, hCinv, hinv⟩ := hinv3
  let DTH : ℕ → ℝ := pccJetC (E := E)
  let DR : ℕ → ℝ := ricciJetC (E := E)
  let Kjet : ℝ := 8 * (∑ i ∈ Finset.range 4, DTH i) +
    8 * (∑ i ∈ Finset.range 4, DR i)
  let C₃ : ℝ := Real.sqrt Kjet * Cinv
  let C : ℝ := C₂ + C₃
  have hDTH_nn : ∀ i, 0 ≤ DTH i := by
    intro i
    simpa only [DTH] using pccJetC_nonneg (E := E) i
  have hDR_nn : ∀ i, 0 ≤ DR i := by
    intro i
    simpa only [DR] using ricciJetC_nonneg (E := E) i
  have hKjet : 0 ≤ Kjet := by
    dsimp only [Kjet]
    exact add_nonneg
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hDTH_nn i))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hDR_nn i))
  have hC₃ : 0 ≤ C₃ := by
    dsimp only [C₃]
    positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg hC₂ hC₃
  refine ⟨min ρ₂ ρ₃, C, lt_min hρ₂ hρ₃, hC, ?_⟩
  intro g hEq hjet T T' δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT' s hs0 hs1
  have hRρ₂ : R ≤ ρ₂ := hRρ.trans (min_le_left ρ₂ ρ₃)
  have hRρ₃ : R ≤ ρ₃ := hRρ.trans (min_le_right ρ₂ ρ₃)
  obtain ⟨hphi₂_pt, _⟩ :=
    hphi₂ g hEq hjet T T' hδ_lt hδ hδ'_lt hδ' hR hRρ₂ hT hT' hs0 hs1
  have hC₂_le : C₂ ≤ C := by
    dsimp only [C]
    linarith
  have hpoint : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
            deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
        (C * R) ^ 2 := by
    intro x
    exact (hphi₂_pt x).trans
      (pow_le_pow_left₀ (mul_nonneg hC₂ hR)
        (mul_le_mul_of_nonneg_right hC₂_le hR) 2)
  have hDTH : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
          (Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g₁ -
            Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g)‖ ^ 2 ≤
        DTH i * ∑ j ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
    intro g₁ i
    simpa only [DTH] using trace_l2_le (I := I) (M := M) g g₁ i
  have hDR : ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g₁ -
            Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g)‖ ^ 2 ≤
        DR i * ∑ j ∈ Finset.range (i + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
    intro g₁ i
    simpa only [DR] using ricci_l2_le (I := I) (M := M) g g₁ i
  let P : SmoothCcTensor g 0 2 := convexPerturbation (I := I) g T T' s
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g T T' hδ hδ' s
  let N : ℝ :=
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖
  have hN : 0 ≤ N := by
    dsimp only [N]
    positivity
  have hP₂ : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ R := by
    simpa [P] using convexPerturbation_hsNorm_le (I := I) (M := M) g T T' hs0 hs1 hT hT'
  have hP₃ : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) P‖ ≤ N := by
    have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
    rw [show P = (1 - s) • T' + s • T from rfl,
      TensorHilbert.CovariantJet.ccTensorToHs_add, TensorHilbert.CovariantJet.ccTensorToHs_smul, TensorHilbert.CovariantJet.ccTensorToHs_smul]
    calc
      ‖(1 - s) • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T' +
          s • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
          ≤ ‖(1 - s) • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ +
            ‖s • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ :=
        norm_add_le _ _
      _ = (1 - s) *
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ +
          s * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖ +
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ := by
        exact add_le_add
          (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
          (mul_le_of_le_one_left (norm_nonneg _) hs1)
      _ = N := by
        dsimp only [N]
        ring
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt ⟨hs0, hs1⟩
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    simpa [g₁, P] using metricPerturbationPath_inner_of_mem
      (I := I) g T T' hδ hδ' hs_mem y v w
  obtain ⟨_, hinv_jet⟩ :=
    hinv g hEq hjet P g₁ (hP₂.trans hRρ₃) htie
  have hinv_scale :
      (Cinv * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) P‖) ^ 2 ≤
        (Cinv * N) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hCinv (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hP₃ hCinv) 2
  have hinv_jet_N : (∑ j ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
        (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
        (Cinv * N) ^ 2 := hinv_jet.trans hinv_scale
  let DTHs : SmoothCcTensor g 4 2 :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g₁ -
      Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g
  let DRs : SmoothCcTensor g 4 2 :=
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g₁ -
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g
  let Dev : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g₁ -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let ρA : Equiv.Perm (Fin 4) :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermA
  let ρAT : Equiv.Perm (Fin 4) :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose
  have hdev_eq : Dev =
      reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
        reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT -
          (DRs + DRs) := by
    dsimp [Dev, DTHs, DRs]
    rw [deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g g₁,
      deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g g,
      reindexCoefficientInputSlots_sub g _ _ ρA,
      reindexCoefficientInputSlots_sub g _ _ ρAT]
    abel
  have hDTHsum : (∑ i ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) ≤
      (∑ i ∈ Finset.range 4, DTH i) * (Cinv * N) ^ 2 := by
    calc
      (∑ i ∈ Finset.range 4, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2)
          ≤ ∑ i ∈ Finset.range 4, DTH i * (Cinv * N) ^ 2 := by
            apply Finset.sum_le_sum
            intro i hi
            have hi4 : i < 4 := Finset.mem_range.mp hi
            have hwindow : (∑ j ∈ Finset.range (i + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                  (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
                ∑ j ∈ Finset.range 4,
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                    (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by omega)) (fun j _ _ => sq_nonneg _)
            have hcoeff :
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2 ≤
                  DTH i * ∑ j ∈ Finset.range (i + 1),
                    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                      (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
              simpa [DTHs] using hDTH g₁ i
            exact hcoeff.trans
              (mul_le_mul_of_nonneg_left (hwindow.trans hinv_jet_N) (hDTH_nn i))
      _ = (∑ i ∈ Finset.range 4, DTH i) * (Cinv * N) ^ 2 := by
            rw [Finset.sum_mul]
  have hDRsum : (∑ i ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) ≤
      (∑ i ∈ Finset.range 4, DR i) * (Cinv * N) ^ 2 := by
    calc
      (∑ i ∈ Finset.range 4, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2)
          ≤ ∑ i ∈ Finset.range 4, DR i * (Cinv * N) ^ 2 := by
            apply Finset.sum_le_sum
            intro i hi
            have hi4 : i < 4 := Finset.mem_range.mp hi
            have hwindow : (∑ j ∈ Finset.range (i + 1),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                  (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
                ∑ j ∈ Finset.range 4,
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                    (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by omega)) (fun j _ _ => sq_nonneg _)
            have hcoeff :
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2 ≤
                  DR i * ∑ j ∈ Finset.range (i + 1),
                    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                      (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2 := by
              simpa [DRs] using hDR g₁ i
            exact hcoeff.trans
              (mul_le_mul_of_nonneg_left (hwindow.trans hinv_jet_N) (hDR_nn i))
      _ = (∑ i ∈ Finset.range 4, DR i) * (Cinv * N) ^ 2 := by
            rw [Finset.sum_mul]
  have hdev_sum : (∑ i ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2) ≤
      8 * (∑ i ∈ Finset.range 4,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) +
      8 * (∑ i ∈ Finset.range 4,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
    have hsub : (∑ i ∈ Finset.range 4,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2) ≤
        2 * (∑ i ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
            (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
              reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) +
        2 * (∑ i ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) := by
      calc
        (∑ i ∈ Finset.range 4, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2)
            ≤ ∑ i ∈ Finset.range 4,
              (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
                  (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
                    reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2 +
                2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  rw [hdev_eq, iteratedCovGrad_sub]
                  exact norm_sq_sub_le _ _
        _ = 2 * (∑ i ∈ Finset.range 4,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
                (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
                  reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) +
            2 * (∑ i ∈ Finset.range 4,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have hAB : (∑ i ∈ Finset.range 4,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
          (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
            reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) ≤
        4 * (∑ i ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) := by
      calc
        _ ≤ ∑ i ∈ Finset.range 4,
            (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
                (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA)‖ ^ 2 +
              2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
                (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT)‖ ^ 2) := by
                apply Finset.sum_le_sum
                intro i hi
                rw [iteratedCovGrad_add]
                exact norm_sq_add_le _ _
        _ = 4 * (∑ i ∈ Finset.range 4,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DTHs‖ ^ 2) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              simp only [norm_sq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g 4 2]
              ring
    have hCC : (∑ i ∈ Finset.range 4,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i (DRs + DRs)‖ ^ 2) ≤
        4 * (∑ i ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
      calc
        _ ≤ ∑ i ∈ Finset.range 4,
            (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2 +
              2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
                apply Finset.sum_le_sum
                intro i hi
                rw [iteratedCovGrad_add]
                exact norm_sq_add_le _ _
        _ = 4 * (∑ i ∈ Finset.range 4,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i DRs‖ ^ 2) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
    linarith
  have hraw : (∑ i ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2) ≤
      Kjet * (Cinv * N) ^ 2 := by
    dsimp only [Kjet]
    nlinarith
  have htarget : (C₃ * N) ^ 2 = Kjet * (Cinv * N) ^ 2 := by
    dsimp only [C₃]
    rw [show (Real.sqrt Kjet * Cinv * N) ^ 2 =
        (Real.sqrt Kjet) ^ 2 * (Cinv * N) ^ 2 by ring,
      Real.sq_sqrt hKjet]
  refine ⟨hpoint, ?_⟩
  have hjet_C₃ : (∑ i ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i Dev‖ ^ 2) ≤
      (C₃ * N) ^ 2 := by
    rw [htarget]
    exact hraw
  have hC₃_le : C₃ ≤ C := by
    dsimp only [C]
    linarith
  simpa only [Dev, g₁, N] using hjet_C₃.trans
    (pow_le_pow_left₀ (mul_nonneg hC₃ hN)
      (mul_le_mul_of_nonneg_right hC₃_le hN) 2)

theorem exists_principalDefect_path_bound
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ}
    (hinv2 : ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M),
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 2 2 x
                ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x) ≤
              (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2) ∧
            (∑ j ∈ Finset.range 3,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
              (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2)
    (hinv3 : ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M),
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
          (∀ (y : M) (v w : TangentSpace I y),
            g₁.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 2 2 x
                ((inverseMetricDifferenceSlotCoefficient (I := I) g g₁).toSection x) ≤
              (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2) ∧
            (∑ j ∈ Finset.range 4,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                (inverseMetricDifferenceSlotCoefficient (I := I) g g₁)‖ ^ 2) ≤
              (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) ^ 2) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          {δ : ℝ} (_hδ_lt : δ < 1)
          (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound g (ccTensorBilinSymm (I := I) g T) δ)
          {δ' : ℝ} (_hδ'_lt : δ' < 1)
          (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound g (ccTensorBilinSymm (I := I) g T') δ')
          {R : ℝ}, 0 ≤ R → R ≤ ρ →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g 4 2 x
                  ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
                (C * R) ^ 2) ∧
              (∑ j ∈ Finset.range 3,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 j
                  (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)‖ ^ 2) ≤
                (C * R) ^ 2 ∧
              (∑ j ∈ Finset.range 4,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 j
                  (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)‖ ^ 2) ≤
                (C *
                  (‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
                    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖)) ^ 2 := by
  classical
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, hφ₂⟩ :=
    exists_principalDefect_path_bound_h2 (I := I) (M := M) gBase hinv2
  obtain ⟨ρ₃, C₃, hρ₃, hC₃, hφ₃⟩ :=
    exists_principalDefect_path_bound_h3 (I := I) (M := M) gBase hinv2 hinv3
  refine ⟨min ρ₂ ρ₃, C₂ + C₃, lt_min hρ₂ hρ₃, add_nonneg hC₂ hC₃, ?_⟩
  intro g hEq hjet T T' δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT' s hs0 hs1
  have hR₂ : R ≤ ρ₂ := hRρ.trans (min_le_left ρ₂ ρ₃)
  have hR₃ : R ≤ ρ₃ := hRρ.trans (min_le_right ρ₂ ρ₃)
  obtain ⟨_, hsum₂⟩ :=
    hφ₂ g hEq hjet T T' hδ_lt hδ hδ'_lt hδ' hR hR₂ hT hT' hs0 hs1
  obtain ⟨hpoint₃, hsum₃⟩ :=
    hφ₃ g hEq hjet T T' hδ_lt hδ hδ'_lt hδ' hR hR₃ hT hT' hs0 hs1
  have hC₂le : C₂ ≤ C₂ + C₃ := le_add_of_nonneg_right hC₃
  have hC₃le : C₃ ≤ C₂ + C₃ := le_add_of_nonneg_left hC₂
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (hpoint₃ x).trans (pow_le_pow_left₀ (mul_nonneg hC₃ hR)
      (mul_le_mul_of_nonneg_right hC₃le hR) 2)
  · exact hsum₂.trans (pow_le_pow_left₀ (mul_nonneg hC₂ hR)
      (mul_le_mul_of_nonneg_right hC₂le hR) 2)
  · let S := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖
    have hS : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hCS : C₃ * S ≤ (C₂ + C₃) * S :=
      mul_le_mul_of_nonneg_right hC₃le hS
    exact hsum₃.trans (pow_le_pow_left₀ (mul_nonneg hC₃ hS) hCS 2)

end DifferentialGeometry.Analysis.Spectral

end
