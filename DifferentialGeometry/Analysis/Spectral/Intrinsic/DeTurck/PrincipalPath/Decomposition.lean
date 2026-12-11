module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.CoefficientBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.AtZero
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.PathIntegral

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (
  riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sub_le)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter Topology DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Operator.Tensor
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem phi_dev_joint
    (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
      (ccTensorBilinSymm (I := I) g₀ T') δ') :
    Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 4
      (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)
      (δ := δ) (δ' := δ') := by
  have hpath := rhs_top_path_joint (I := I) (M := M) g₀ T T' hδ hδ'
  have hconst : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 4 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 4 2 ℝ E)
        (E := fun z : M => TensorRSSpace 4 2 I z) p.1
        ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection.contMDiff.comp_contMDiffOn
      contMDiffOn_fst
  have hsub := Tensor.CovGrad.Parametric.joint_rs_sub (I := I) (r := 4) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)).toSection p.1)
    (fun p : M × ℝ => (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection p.1)
    hpath hconst
  refine hsub.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (TensorRSModel 4 2 ℝ E)
    (E := fun z : M => TensorRSSpace 4 2 I z) p.1 t) ?_
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem lieDecomposition2_cap
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ0 : 0 ≤ δ)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((lieDecomposition2 (I := I) (M := M) g T hδ hδZ s).toSection x) ≤
      (4 * deTurckTermFibreConst (Module.finrank ℝ E) *
        (δ / (1 - δ) ^ 2)) ^ 2 := by
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let P := convexPerturbation (I := I) g T 0 s
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g P y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem
      (I := I) g T 0 hδ hδZ hsmem y v w
  have hP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g T 0 hδ hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
        abs_of_nonneg hs.1]
      ring
    rwa [heq] at hraw
  let B := deTurckTermFibreConst (Module.finrank ℝ E) *
    (δ / (1 - δ) ^ 2)
  have hmono : ∀ σ : Equiv.Perm (Fin 4),
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          ((DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialCoeffField (I := I) (M := M) g gm
            (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T))
            (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T)) σ).toSection x) ≤ B ^ 2 := by
    intro σ
    have hunit : ∀ (y : M) (v w : TangentSpace I y),
        |Tensor0SSpace.toModel
          (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T) y) ![(v : E), (w : E)]| ≤
          δ * Real.sqrt (g.inner y v v) * Real.sqrt (g.inner y w w) := by
      intro y v w
      change |Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T) y ![v, w]| ≤ _
      rw [Parabolic.RicciLinearization.CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local, Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm]
      exact hδ y v w
    rw [DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialCoeffField_toSection]
    simpa only [B] using
      (Parabolic.RicciLinearization.Curvature.riemannianFiberNormSq_curvatureDecompositionMonomialBiContrFib_le
        (I := I) (M := M) g gm P htie hδ_lt hP
        (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T))
        hδ0 hunit σ x)
  have heps : ∀ i : Fin 3, |lieDecompositionEps i| ≤ (1 : ℝ) := by
    intro i
    fin_cases i <;> simp [lieDecompositionEps]
  let U : Fin 3 → TensorRSSpace 4 2 I x := fun i =>
    ((lieDecompositionEps i) •
      DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialCoeffField (I := I) (M := M) g gm
        (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T))
        (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T))
        (lieDecompositionQ i)).toSection x
  have hterm : ∀ i : Fin 3,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          (U i) ≤ B ^ 2 := by
    intro i
    simp only [U]
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul]
    have he2 : (lieDecompositionEps i) ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (lieDecompositionEps i), sq_abs (lieDecompositionEps i), heps i]
    exact (mul_le_mul he2 (hmono (lieDecompositionQ i))
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 2 x _) (by norm_num)).trans
      (by nlinarith [sq_nonneg B])
  rw [lieDecomposition2, Parabolic.RicciLinearization.PalatiniDecomposition.deTurckLieCovariantDerivativeDecompositionC2Family_eq_ccTensor02Symm_weight,
    SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul]
  simp only [Fin.sum_univ_three, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_add, Pi.add_apply]
  change s ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
    (U 0 + U 1 + U 2) ≤ _
  have hadd01 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 4 2 x (U 0) (U 1)
  have hadd := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 4 2 x (U 0 + U 1) (U 2)
  have hsum : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (U 0 + U 1 + U 2) ≤ 10 * B ^ 2 := by
    nlinarith [hterm 0, hterm 1, hterm 2, hadd01, hadd]
  have hsum0 := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 4 2 x (U 0 + U 1 + U 2)
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hscaled : s ^ 2 * riemannianFiberNormSq
      (I := I) (M := M) g 4 2 x (U 0 + U 1 + U 2) ≤ 10 * B ^ 2 := by
    exact (mul_le_mul_of_nonneg_right hs2 hsum0).trans (by simpa using hsum)
  have htarget : (4 * deTurckTermFibreConst (Module.finrank ℝ E) *
      (δ / (1 - δ) ^ 2)) ^ 2 = 16 * B ^ 2 := by
    simp only [B]
    ring
  rw [htarget]
  nlinarith [hscaled, sq_nonneg B]

omit [I.Boundaryless] in
theorem metricPrincipalDefect_cap
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
        {δ : ℝ}, δ < 1 → 0 ≤ δ →
        (∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ →
        ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
          (K * (δ / (1 - δ))) ^ 2 := by
  obtain ⟨CTH, hCTH0, hCTH⟩ :=
    traceHessianCoeff_sub_jet_norm_sq_le
      (I := I) (M := M) g
  obtain ⟨CR, hCR0, hCR⟩ :=
    DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.exists_ricciDeTurckPrincipalCoefficient_sub_pointwise_jet_bound
      (I := I) (M := M) g
  let K0 : ℝ := 8 * CTH 0 + 8 * CR 0
  let n : ℝ := Module.finrank ℝ E
  let K : ℝ := Real.sqrt K0 * n
  have hK0 : 0 ≤ K0 := by
    dsimp only [K0]
    exact add_nonneg (mul_nonneg (by norm_num) (hCTH0 0))
      (mul_nonneg (by norm_num) (hCR0 0))
  refine ⟨K, mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _), ?_⟩
  intro gm P δ hδ_lt hδ htie hP x
  let DTH : SmoothCcTensor g 4 2 :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g gm -
      Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g g
  let DR : SmoothCcTensor g 4 2 :=
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g gm -
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g
  let Dev : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gm -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let ρA := Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermA
  let ρAT := Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose
  have hDev : Dev =
      reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρA +
        reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρAT - (DR + DR) := by
    dsimp only [Dev, DTH, DR]
    rw [deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g gm,
      deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g g,
      reindexCoefficientInputSlots_sub g _ _ ρA, reindexCoefficientInputSlots_sub g _ _ ρAT]
    abel
  let S : ℝ := riemannianFiberNormSq (I := I) (M := M) g 2 2 x
    ((inverseMetricDifferenceSlotCoefficient (I := I) g gm).toSection x)
  have hS : S ≤ (n * (δ / (1 - δ))) ^ 2 := by
    dsimp only [S, n]
    change riemannianFiberNormSq (I := I) (M := M) g 2 2 x
      (show TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM
          (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.metricComparisonDifferenceSlotEndo
            (I := I) g gm x)) ≤ _
    exact
      DifferentialGeometry.Analysis.Sobolev.TensorHilbert.riemannianFiberNormSq_gInvDiffSlotEndo_le
        (I := I) (M := M) g gm (ccTensorBilinSymm (I := I) g P)
          htie hδ_lt hδ hP x
  have hTH : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (DTH.toSection x) ≤ CTH 0 * S := by
    simpa [DTH, S] using hCTH gm 0 x
  have hR : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (DR.toSection x) ≤ CR 0 * S := by
    simpa [DR, S] using hCR gm 0 x
  have hAr : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρA).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x (DTH.toSection x) := by
    rw [reindexCoefficientInputSlots_toSection]
    exact Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
      (I := I) (M := M) g 4 2 x ρA (DTH.toSection x)
  have hATr : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρAT).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x (DTH.toSection x) := by
    rw [reindexCoefficientInputSlots_toSection]
    exact Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
      (I := I) (M := M) g 4 2 x ρAT (DTH.toSection x)
  have hsub := riemannianFiberNormSq_sub_le (I := I) (M := M) g 4 2 x
    ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρA).toSection x +
      (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρAT).toSection x)
    (DR.toSection x + DR.toSection x)
  have hadd1 := riemannianFiberNormSq_add_le (I := I) (M := M) g 4 2 x
    ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρA).toSection x)
    ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρAT).toSection x)
  have hadd2 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 4 2 x (DR.toSection x) (DR.toSection x)
  have h0 : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρA).toSection x +
        (reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρAT).toSection x -
        (DR.toSection x + DR.toSection x)) ≤
      4 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρA).toSection x) +
        4 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          ((reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTH ρAT).toSection x) +
        8 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          (DR.toSection x) := by
    linarith
  rw [hAr, hATr] at h0
  have hraw : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (Dev.toSection x) ≤ K0 * S := by
    rw [hDev]
    simp only [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add,
      ContMDiffSection.coe_sub, ContMDiffSection.coe_add, Pi.sub_apply, Pi.add_apply]
    dsimp only [K0]
    nlinarith [h0, hTH, hR, hCTH0 0, hCR0 0]
  change riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (Dev.toSection x) ≤ _
  have hscaled := hraw.trans (mul_le_mul_of_nonneg_left hS hK0)
  have htarget : (K * (δ / (1 - δ))) ^ 2 =
      K0 * (n * (δ / (1 - δ))) ^ 2 := by
    dsimp only [K]
    rw [show (Real.sqrt K0 * n * (δ / (1 - δ))) ^ 2 =
      (Real.sqrt K0) ^ 2 * (n * (δ / (1 - δ))) ^ 2 by ring,
      Real.sq_sqrt hK0]
  rw [htarget]
  exact hscaled

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem path_add_sub_cap
    (g : SmoothRiemannianMetric I M) (r : ℕ)
    {δ δ' : ℝ}
    (hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (Φ Ψ : ℝ → SmoothCcTensor g r 2) (C : SmoothCcTensor g r 2)
    (hΦ : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g r Φ
      (δ := δ) (δ' := δ'))
    (hΨ : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g r Ψ
      (δ := δ) (δ' := δ'))
    (hK : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g r
      (fun t => Φ t + Ψ t - C) (δ := δ) (δ' := δ'))
    (x : M) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hcap : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      riemannianFiberNormSq (I := I) (M := M) g r 2 x
          ((Φ t + Ψ t - C).toSection x) ≤ Λ ^ 2) :
    riemannianFiberNormSq (I := I) (M := M) g r 2 x
        ((Tensor.CovGrad.Parametric.pathIntegralCoeffField (I := I) (M := M) g r 2 Φ
              (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen hSI hΦ +
            Tensor.CovGrad.Parametric.pathIntegralCoeffField (I := I) (M := M) g r 2 Ψ
              (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen hSI hΨ -
            C).toSection x) ≤ Λ ^ 2 := by
  let K : ℝ → SmoothCcTensor g r 2 := fun t => Φ t + Ψ t - C
  let PK := Tensor.CovGrad.Parametric.pathIntegralCoeffField (I := I) (M := M) g r 2 K
    (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen hSI hK
  have hcK := jointContMDiff_toModel_continuous_slice
    (I := I) g r 2 K (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hK x
  have heq :
      Tensor.CovGrad.Parametric.pathIntegralCoeffField (I := I) (M := M) g r 2 Φ
            (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen hSI hΦ +
          Tensor.CovGrad.Parametric.pathIntegralCoeffField (I := I) (M := M) g r 2 Ψ
            (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen hSI hΨ -
          C = PK := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro y
    have hsub : ∀ a b : TensorRSSpace r 2 I y,
        TensorRSSpace.toModel (a - b) =
          TensorRSSpace.toModel a - TensorRSSpace.toModel b :=
      fun a b => (tensorRSSpaceContinuousLinearEquiv (I := I) r 2 y).map_sub a b
    apply (show Function.Injective (fun T : TensorRSSpace _ _ I _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective)
    have hcΦ := jointContMDiff_toModel_continuous_slice
      (I := I) g r 2 Φ (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hΦ y
    have hcΨ := jointContMDiff_toModel_continuous_slice
      (I := I) g r 2 Ψ (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hΨ y
    have hIΦ : IntervalIntegrable (fun t : ℝ =>
        TensorRSSpace.toModel ((Φ t).toSection y)) MeasureTheory.volume 0 1 :=
      (hcΦ.mono hSI).intervalIntegrable
    have hIΨ : IntervalIntegrable (fun t : ℝ =>
        TensorRSSpace.toModel ((Ψ t).toSection y)) MeasureTheory.volume 0 1 :=
      (hcΨ.mono hSI).intervalIntegrable
    dsimp only [PK]
    simp only [SmoothCcTensor.toSection_add,
      SmoothCcTensor.toSection_sub, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
      Pi.add_apply, Pi.sub_apply, TensorRSSpace.toModel_add, hsub]
    rw [Tensor.CovGrad.Parametric.pathIntegralCoeffField_toModel (I := I) (M := M) g r 2 Φ
        (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
        metricPerturbationPathDomain_isOpen hSI hΦ y,
      Tensor.CovGrad.Parametric.pathIntegralCoeffField_toModel (I := I) (M := M) g r 2 Ψ
        (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
        metricPerturbationPathDomain_isOpen hSI hΨ y,
      Tensor.CovGrad.Parametric.pathIntegralCoeffField_toModel (I := I) (M := M) g r 2 K
        (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
        metricPerturbationPathDomain_isOpen hSI hK y]
    simp only [K, SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub,
      ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
      TensorRSSpace.toModel_add, hsub]
    rw [intervalIntegral.integral_sub (hIΦ.add hIΨ) intervalIntegrable_const,
      intervalIntegral.integral_add hIΦ hIΨ, intervalIntegral.integral_const]
    norm_num
  rw [heq]
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain (δ := δ) (δ' := δ') := by
    simpa only [Set.uIcc_of_le zero_le_one] using hSI
  apply Tensor.CovGrad.Parametric.riemannianFiberNormSq_pathIntegralCoeffField_le_sq
    (I := I) (M := M) g r 2 K
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) metricPerturbationPathDomain_isOpen hSI hK
      x Λ (hcK.mono hIcc)
  intro t ht
  have hsqrt := Real.sqrt_le_sqrt (hcap t ht)
  simpa only [K, Real.sqrt_sq hΛ] using hsqrt

theorem phi_dev_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_lt : δ < 1)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (_hδ'_lt : δ' < 1)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ}, 0 ≤ R → R ≤ ρ →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R →
        ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
                ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x) ≤
              (C * R) ^ 2) ∧
            (∑ i ∈ Finset.range 3,
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
                (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)‖ ^ 2) ≤
              (C * R) ^ 2 := by
  classical
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ := exists_inverseMetricDifferenceSlotCoefficient_secondOrder_bound (I := I) (M := M) hDim g₀
  obtain ⟨CTH, hCTH_nn, hCTH⟩ :=
    traceHessianCoeff_sub_jet_norm_sq_le
      (I := I) (M := M) g₀
  obtain ⟨CR, hCR_nn, hCR⟩ :=
    DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.exists_ricciDeTurckPrincipalCoefficient_sub_pointwise_jet_bound
      (I := I) (M := M) g₀
  obtain ⟨DTH, hDTH_nn, hDTH⟩ :=
    traceHessianCoeff_sub_background_jetL2_le_inverseMetricDifferenceSlotCoefficient_jetL2
      (I := I) (M := M) g₀
  obtain ⟨DR, hDR_nn, hDR⟩ :=
    ricciDeTurckPrincipalCoefficient_sub_jet_l2_sq_le
      (I := I) (M := M) g₀
  let Kpt : ℝ := 8 * CTH 0 + 8 * CR 0
  let Kjet : ℝ := 8 * (∑ i ∈ Finset.range 3, DTH i) +
    8 * (∑ i ∈ Finset.range 3, DR i)
  let K : ℝ := Kpt + Kjet
  let C : ℝ := Real.sqrt K * Cinv
  have hKpt : 0 ≤ Kpt := by
    dsimp only [Kpt]
    exact add_nonneg (mul_nonneg (by norm_num) (hCTH_nn 0))
      (mul_nonneg (by norm_num) (hCR_nn 0))
  have hKjet : 0 ≤ Kjet := by
    dsimp only [Kjet]
    exact add_nonneg
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hDTH_nn i))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hDR_nn i))
  have hK : 0 ≤ K := add_nonneg hKpt hKjet
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg K) hCinv
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T T' δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT' s hs0 hs1
  let P : SmoothCcTensor g₀ 0 2 := convexPerturbation (I := I) g₀ T T' s
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
  have hP : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) P‖ ≤ R := by
    exact convexPerturbation_hsNorm_le (I := I) (M := M) g₀ T T' hs0 hs1 hT hT'
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt ⟨hs0, hs1⟩
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm (I := I) g₀ P y v w := by
    intro y v w
    exact metricPerturbationPath_inner_of_mem
      (I := I) g₀ T T' hδ hδ' hs_mem y v w
  obtain ⟨hinv_pt, hinv_jet⟩ := hinv P g₁ (hP.trans hRρ) htie
  have hinv_scale :
      (Cinv * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) P‖) ^ 2 ≤
        (Cinv * R) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hCinv (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hP hCinv) 2
  have hinv_jet_R : (∑ j ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤
        (Cinv * R) ^ 2 := hinv_jet.trans hinv_scale
  let DTHs : SmoothCcTensor g₀ 4 2 :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₁ -
      Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianCoeff (I := I) (M := M) g₀ g₀
  let DRs : SmoothCcTensor g₀ 4 2 :=
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁ -
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀
  let Dev : SmoothCcTensor g₀ 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₁ -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀
  let ρA : Equiv.Perm (Fin 4) :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermA
  let ρAT : Equiv.Perm (Fin 4) :=
    Parabolic.RicciLinearization.CovariantJetDecomposition.traceHessianSlotPerm⁻¹ * Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose
  have hdev_eq : Dev =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA +
        reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT -
          (DRs + DRs) := by
    dsimp only [Dev, DTHs, DRs]
    rw [deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g₀ g₁,
      deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g₀ g₀,
      reindexCoefficientInputSlots_sub g₀ _ _ ρA,
      reindexCoefficientInputSlots_sub g₀ _ _ ρAT]
    abel
  have htarget : (C * R) ^ 2 = K * (Cinv * R) ^ 2 := by
    dsimp only [C]
    rw [show (Real.sqrt K * Cinv * R) ^ 2 =
        (Real.sqrt K) ^ 2 * (Cinv * R) ^ 2 by ring,
      Real.sq_sqrt hK]
  refine ⟨?_, ?_⟩
  · intro x
    let Ks : ℝ := riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
      ((inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁).toSection x)
    have hKs : Ks ≤ (Cinv * R) ^ 2 := (hinv_pt x).trans hinv_scale
    have hKs_nn : 0 ≤ Ks := by
      dsimp only [Ks]
      exact riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 2 x _
    have hTH0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        (DTHs.toSection x) ≤ CTH 0 * Ks := by
      simpa [DTHs, Ks] using hCTH g₁ 0 x
    have hR0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        (DRs.toSection x) ≤ CR 0 * Ks := by
      simpa [DRs, Ks] using hCR g₁ 0 x
    have hAr : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (DTHs.toSection x) := by
      rw [reindexCoefficientInputSlots_toSection]
      exact Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
        (I := I) (M := M) g₀ 4 2 x ρA
          (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from DTHs.toSection x)
    have hATr : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (DTHs.toSection x) := by
      rw [reindexCoefficientInputSlots_toSection]
      exact Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber
        (I := I) (M := M) g₀ 4 2 x ρAT
          (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from DTHs.toSection x)
    have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        (Dev.toSection x) ≤
          4 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA).toSection x) +
          4 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT).toSection x) +
          8 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            (DRs.toSection x) := by
      rw [hdev_eq]
      simp only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
        SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
      have hsub := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA).toSection x +
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT).toSection x)
        (DRs.toSection x + DRs.toSection x)
      have hadd1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 2 x
        ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA).toSection x)
        ((reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT).toSection x)
      have hadd2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 2 x
        (DRs.toSection x) (DRs.toSection x)
      linarith only [hsub, hadd1, hadd2]
    rw [hAr, hATr] at h0
    have hraw : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        (Dev.toSection x) ≤ Kpt * (Cinv * R) ^ 2 := by
      have hcoeff_scaled : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          (Dev.toSection x) ≤ Kpt * Ks := by
        dsimp only [Kpt]
        linarith only [h0, hTH0, hR0]
      exact hcoeff_scaled.trans (mul_le_mul_of_nonneg_left hKs hKpt)
    rw [htarget]
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hKjet) (sq_nonneg _))
  · have hDTHsum : (∑ i ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DTHs‖ ^ 2) ≤
        (∑ i ∈ Finset.range 3, DTH i) * (Cinv * R) ^ 2 := by
      calc
        (∑ i ∈ Finset.range 3, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DTHs‖ ^ 2)
            ≤ ∑ i ∈ Finset.range 3, DTH i * (Cinv * R) ^ 2 := by
              apply Finset.sum_le_sum
              intro i hi
              have hi3 : i < 3 := Finset.mem_range.mp hi
              have hwindow : (∑ j ∈ Finset.range (i + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
                    (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤
                  ∑ j ∈ Finset.range 3,
                    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
                      (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (Nat.succ_le_of_lt hi3)) (fun j _ _ => sq_nonneg _)
              have hcoeff :
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DTHs‖ ^ 2 ≤
                    DTH i * ∑ j ∈ Finset.range (i + 1),
                      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
                        (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
                exact hDTH g₁ i
              exact hcoeff.trans
                (mul_le_mul_of_nonneg_left (hwindow.trans hinv_jet_R) (hDTH_nn i))
        _ = (∑ i ∈ Finset.range 3, DTH i) * (Cinv * R) ^ 2 := by
              rw [Finset.sum_mul]
    have hDRsum : (∑ i ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DRs‖ ^ 2) ≤
        (∑ i ∈ Finset.range 3, DR i) * (Cinv * R) ^ 2 := by
      calc
        (∑ i ∈ Finset.range 3, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DRs‖ ^ 2)
            ≤ ∑ i ∈ Finset.range 3, DR i * (Cinv * R) ^ 2 := by
              apply Finset.sum_le_sum
              intro i hi
              have hi3 : i < 3 := Finset.mem_range.mp hi
              have hwindow : (∑ j ∈ Finset.range (i + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
                    (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤
                  ∑ j ∈ Finset.range 3,
                    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
                      (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (Nat.succ_le_of_lt hi3)) (fun j _ _ => sq_nonneg _)
              have hcoeff :
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DRs‖ ^ 2 ≤
                    DR i * ∑ j ∈ Finset.range (i + 1),
                      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
                        (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
                exact hDR g₁ i
              exact hcoeff.trans
                (mul_le_mul_of_nonneg_left (hwindow.trans hinv_jet_R) (hDR_nn i))
        _ = (∑ i ∈ Finset.range 3, DR i) * (Cinv * R) ^ 2 := by
              rw [Finset.sum_mul]
    have hdev_sum : (∑ i ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i Dev‖ ^ 2) ≤
        8 * (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DTHs‖ ^ 2) +
        8 * (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DRs‖ ^ 2) := by
      calc
        (∑ i ∈ Finset.range 3, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i Dev‖ ^ 2)
            ≤ ∑ i ∈ Finset.range 3,
              (8 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DTHs‖ ^ 2 +
                8 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DRs‖ ^ 2) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  rw [hdev_eq, iteratedCovGrad_sub, iteratedCovGrad_add,
                    iteratedCovGrad_add]
                  have hsub := norm_sq_sub_le
                    (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
                        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA) +
                      CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
                        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT))
                    (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DRs +
                      CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DRs)
                  have hAB := norm_sq_add_le
                    (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
                      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρA))
                    (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
                      (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 DTHs ρAT))
                  have hCC := norm_sq_add_le
                    (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DRs)
                    (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DRs)
                  simp only [norm_sq_iteratedCovGrad_reindexCoefficientInputSlots_eq
                    (I := I) (M := M) g₀ 4 2] at hAB
                  linarith only [hsub, hAB, hCC]
        _ = 8 * (∑ i ∈ Finset.range 3,
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DTHs‖ ^ 2) +
            8 * (∑ i ∈ Finset.range 3,
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i DRs‖ ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    have hraw : (∑ i ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i Dev‖ ^ 2) ≤
        Kjet * (Cinv * R) ^ 2 := by
      dsimp only [Kjet]
      nlinarith only [hdev_sum, hDTHsum, hDRsum]
    rw [htarget]
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hKpt) (sq_nonneg _))

theorem top_path_dev_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ}, 0 ≤ R → R ≤ ρ →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
                ((rhsTopPathIntegral (I := I) (M := M) g₀ T T'
                    hδ_lt hδ hδ'_lt hδ' -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x) ≤
              (C * R) ^ 2) ∧
            (∑ i ∈ Finset.range 3,
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
                (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
                    hδ_lt hδ hδ'_lt hδ' -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)‖ ^ 2) ≤
              (C * R) ^ 2 := by
  classical
  obtain ⟨ρ, C, hρ, hC, hdev⟩ := phi_dev_h2 (I := I) (M := M) hDim g₀
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T T' δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT'
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain (δ := δ) (δ' := δ') := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt
  have hSopen : IsOpen (metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    metricPerturbationPathDomain_isOpen
  let Φ : ℝ → SmoothCcTensor g₀ 4 2 := fun s =>
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀
  have hjpath := rhs_top_path_joint (I := I) (M := M) g₀ T T' hδ hδ'
  have hjdev : Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 4 Φ
      (δ := δ) (δ' := δ') := by
    simpa [Φ] using phi_dev_joint (I := I) (M := M) g₀ T T' hδ hδ'
  let Pdev : SmoothCcTensor g₀ 4 2 :=
    Tensor.CovGrad.Parametric.pathIntegralCoeffField (I := I) (M := M) g₀ 4 2 Φ
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjdev
  have hcpath : ∀ x : M, ContinuousOn (fun t : ℝ =>
      TensorRSSpace.toModel
        ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t)).toSection x))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    intro x
    have h := hjpath
    rw [Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness] at h
    exact jointContMDiff_toModel_continuous_slice (I := I) g₀ 4 2
      (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) h x
  have hcdev : ∀ x : M, ContinuousOn (fun t : ℝ =>
      TensorRSSpace.toModel ((Φ t).toSection x))
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := fun x =>
    jointContMDiff_toModel_continuous_slice (I := I) g₀ 4 2 Φ
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hjdev x
  have heq : rhsTopPathIntegral (I := I) (M := M) g₀ T T'
      hδ_lt hδ hδ'_lt hδ' -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀ = Pdev := by
    have hPeq : rhsTopPathIntegral (I := I) (M := M) g₀ T T'
        hδ_lt hδ hδ'_lt hδ' =
        Tensor.CovGrad.Parametric.pathIntegralCoeffField (I := I) (M := M) g₀ 4 2
          (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjpath := rfl
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    have hsub : ∀ a b : TensorRSSpace 4 2 I x,
        TensorRSSpace.toModel (a - b) =
          TensorRSSpace.toModel a - TensorRSSpace.toModel b :=
      fun a b => (tensorRSSpaceContinuousLinearEquiv (I := I) 4 2 x).map_sub a b
    apply (show Function.Injective (fun T : TensorRSSpace _ _ I _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective)
    change TensorRSSpace.toModel
        ((rhsTopPathIntegral (I := I) (M := M) g₀ T T'
          hδ_lt hδ hδ'_lt hδ' -
            deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x) =
      TensorRSSpace.toModel (Pdev.toSection x)
    rw [show (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
          hδ_lt hδ hδ'_lt hδ' -
            deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x =
        (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
          hδ_lt hδ hδ'_lt hδ').toSection x -
          (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x from by
      rw [SmoothCcTensor.toSection_sub]; rfl]
    rw [hsub, hPeq]
    dsimp only [Pdev]
    rw [Tensor.CovGrad.Parametric.pathIntegralCoeffField_toModel (I := I) (M := M) g₀ 4 2
        (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
        (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjpath x,
      Tensor.CovGrad.Parametric.pathIntegralCoeffField_toModel (I := I) (M := M) g₀ 4 2 Φ
        (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjdev x]
    have hint : IntervalIntegrable (fun t : ℝ =>
        TensorRSSpace.toModel
          ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t)).toSection x))
        MeasureTheory.volume 0 1 :=
      ((hcpath x).mono hSI).intervalIntegrable
    rw [show (∫ t in (0 : ℝ)..1, TensorRSSpace.toModel ((Φ t).toSection x)) =
        ∫ t in (0 : ℝ)..1,
          (TensorRSSpace.toModel
              ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t)).toSection x) -
            TensorRSSpace.toModel
              ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x)) from
      intervalIntegral.integral_congr (fun t _ => by
        simp only [Φ]
        rw [show (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t) -
                deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x =
              (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' t)).toSection x -
              (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x from by
          rw [SmoothCcTensor.toSection_sub]; rfl]
        rw [hsub])]
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const]
    norm_num
  have hCR : 0 ≤ C * R := mul_nonneg hC hR
  have hper : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((Φ s).toSection x) ≤ (C * R) ^ 2) ∧
        (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i (Φ s)‖ ^ 2) ≤ (C * R) ^ 2 := by
    intro s hs
    simpa [Φ] using hdev T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT' hs.1 hs.2
  refine ⟨?_, ?_⟩
  · intro x
    rw [heq]
    dsimp [Pdev]
    have hsup : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          ((Φ t).toSection x)) ≤ C * R := by
      intro t ht
      calc
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            ((Φ t).toSection x)) ≤ Real.sqrt ((C * R) ^ 2) :=
          Real.sqrt_le_sqrt ((hper t ht).1 x)
        _ = C * R := Real.sqrt_sq hCR
    exact Tensor.CovGrad.Parametric.riemannianFiberNormSq_pathIntegralCoeffField_le_sq
      (I := I) (M := M) g₀ 4 2 Φ
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjdev x
      (C * R) ((hcdev x).mono (Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)) hsup
  · rw [heq]
    dsimp [Pdev]
    exact Tensor.CovGrad.Parametric.path_jetL2_le (I := I) (M := M) g₀ 4 2 2 Φ
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) hSopen hSI hjdev
      (fun t ht => by simpa using (hper t ht).2)

omit [SigmaCompactSpace M] in
theorem top_path_split
    (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
      (ccTensorBilinSymm (I := I) g₀ T') δ')
    (U : SmoothCcTensor g₀ 0 2) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
          hδ_lt hδ hδ'_lt hδ')
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 U) -
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 U =
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
            hδ_lt hδ hδ'_lt hδ' -
          deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 U) +
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
        (metricPrincipalDefectCurvCoeff (I := I) g₀ g₀)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 U) := by
  have hlap : DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 U =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 U) := by
    apply Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    exact Tensor.CovGrad.Metric.rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace
      (I := I) (M := M) g₀ U x v
  rw [hlap, ← OperatorField.Basic.Spectral.operatorFieldApplication_sub_left]
  rw [show rhsTopPathIntegral (I := I) (M := M) g₀ T T'
          hδ_lt hδ hδ'_lt hδ' -
        Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀ =
      (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
          hδ_lt hδ hδ'_lt hδ' -
        deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀) +
      (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀ -
        Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀) by abel]
  rw [OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left,
    metricPrincipalDefect_curvature_contraction (I := I) (M := M) g₀ g₀ U]

theorem fixed_curv_h1
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : SmoothCcTensor g₀ 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
            (metricPrincipalDefectCurvCoeff (I := I) g₀ g₀) U)‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldApplication_c1_h2_h1 (I := I) (M := M) hDim g₀ 2 2
  obtain ⟨K, hK, hKbound⟩ :=
    Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
      (I := I) (M := M) g₀ 2 2 (metricPrincipalDefectCurvCoeff (I := I) g₀ g₀)
  let B0 : ℝ := Real.sqrt K
  let B1 : ℝ := ‖CovariantGradient.covGrad (I := I) (M := M) g₀ 2 2
    (metricPrincipalDefectCurvCoeff (I := I) g₀ g₀)‖
  let C : ℝ := Capp * (B0 + B1)
  have hB0 : 0 ≤ B0 := Real.sqrt_nonneg _
  have hB1 : 0 ≤ B1 := norm_nonneg _
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro U
  have hpoint : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
          ((metricPrincipalDefectCurvCoeff (I := I) g₀ g₀).toSection x) ≤ B0 ^ 2 := by
    intro x
    rw [show B0 ^ 2 = K by dsimp [B0]; exact Real.sq_sqrt hK]
    exact hKbound x
  simpa only [C, B1] using happ
    (metricPrincipalDefectCurvCoeff (I := I) g₀ g₀) U B0 B1 hB0 hB1 hpoint (le_refl B1)

theorem top_path_h1
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ Ctop Clow : ℝ, 0 ≤ Ctop ∧ 0 ≤ Clow ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        (U : SmoothCcTensor g₀ 0 2) (A : ℝ),
        0 ≤ A →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
              ((rhsTopPathIntegral (I := I) (M := M) g₀ T T'
                  hδ_lt hδ hδ'_lt hδ' -
                deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x) ≤
            A ^ 2) →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 j
            (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
                hδ_lt hδ hδ'_lt hδ' -
              deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)‖ ^ 2) ≤ A ^ 2 →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
              (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
                hδ_lt hδ hδ'_lt hδ')
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 U) -
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 U)‖ ≤
          Ctop * A * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
            Clow * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
  obtain ⟨Ctop, hCtop, htop⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_sobolev_norm_apply_second_deriv_le_of_h2_h3 (I := I) (M := M) hDim g₀ 2 2
  obtain ⟨Clow, hClow, hlow⟩ := fixed_curv_h1 (I := I) (M := M) hDim g₀
  refine ⟨Ctop, Clow, hCtop, hClow, ?_⟩
  intro T T' δ hδ_lt hδ δ' hδ'_lt hδ' U A hA hdevPt hdevJet
  have htop' := htop
    (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
        hδ_lt hδ hδ'_lt hδ' -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀)
    U A hA hdevPt hdevJet
  have hlow' := hlow U
  rw [top_path_split (I := I) (M := M) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' U, TensorHilbert.CovariantJet.ccTensorToHs_add]
  exact (norm_add_le _ _).trans (add_le_add htop' hlow')

theorem top_path_ball_h1
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ ρ Ctop Clow : ℝ, 0 < ρ ∧ 0 ≤ Ctop ∧ 0 ≤ Clow ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ}, 0 ≤ R → R ≤ ρ →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R →
        ∀ U : SmoothCcTensor g₀ 0 2,
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
                (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
                  hδ_lt hδ hδ'_lt hδ')
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 U) -
              DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 U)‖ ≤
            Ctop * R * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
              Clow * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
  obtain ⟨ρ, Cdev, hρ, hCdev, hdev⟩ :=
    top_path_dev_h2 (I := I) (M := M) hDim g₀
  obtain ⟨Capp, Clow, hCapp, hClow, happ⟩ :=
    top_path_h1 (I := I) (M := M) hDim g₀
  refine ⟨ρ, Capp * Cdev, Clow, hρ, mul_nonneg hCapp hCdev, hClow, ?_⟩
  intro T T' δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT' U
  obtain ⟨hpt, hjet⟩ := hdev T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT'
  have hA : 0 ≤ Cdev * R := mul_nonneg hCdev hR
  have hbound := happ T T' hδ_lt hδ hδ'_lt hδ' U (Cdev * R)
    hA hpt hjet
  simpa only [mul_assoc] using hbound

end DifferentialGeometry.Analysis.Spectral
