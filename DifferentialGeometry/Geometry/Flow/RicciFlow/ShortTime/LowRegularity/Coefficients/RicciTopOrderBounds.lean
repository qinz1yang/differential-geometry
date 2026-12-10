module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.TopOrderBounds

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg
    riemannianFiberNormSq_add_le riemannianFiberNormSq_sub_le)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Coefficients

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem exists_uniform_riemannianFiberNormSq_ricciConnectionPrincipalCoefficient_le :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2) {δ : ℝ},
        δ ≤ 1 / 3 → 0 ≤ δ →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ →
        (∀ (y : M) (v w : TangentSpace I y),
          gm.inner y v w =
            g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) →
        ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 4 4 x
          ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection x) ≤ K := by
  refine ⟨(27 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) ^ 5, by positivity, ?_⟩
  intro g gm P δ hδ_le hδ0 hP htie x
  exact DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionPrincipalCoefficient_fiberNormSq_le
    (I := I) (M := M) g gm hδ0 hδ_le hP htie x

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem exists_ricciConnectionDifferenceTopOrderCoefficient_path_riemannianFiberNormSq_le :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ}, δ ≤ 1 / 3 → 0 ≤ δ →
        ∀ (hTδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
          (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g
              (0 : SmoothCcTensor g 0 2)) δ)
          {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hTδ hδZ s) T).toSection x) ≤
          (K * (δ / (1 - δ))) ^ 2 := by
  obtain ⟨KD, hKD0, hKD⟩ := exists_uniform_riemannianFiberNormSq_ricciConnectionPrincipalCoefficient_le (I := I) (M := M)
  let K := 2 * deTurckTermFibreConst (Module.finrank ℝ E) * (1 + KD)
  refine ⟨K, mul_nonneg
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith), ?_⟩
  intro g T hT δ hδ_le hδ0 hTδ hδZ s hs x
  let gm := metricPerturbationPath (I := I) g T 0 hTδ hδZ s
  let P := convexPerturbation (I := I) g T 0 s
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g P y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem
      (I := I) g T 0 hTδ hδZ hsmem y v w
  have hP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    convert convexPerturbation_gFibreOpBound
      (I := I) (M := M) g T 0 hTδ hδZ hs.1 hs.2 using 1
    ring
  have hA := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient_fiberNormSq_le (I := I) (M := M) g T hT
    hδ_lt hδ0 hTδ hδZ s hs x
  have hD := hKD g gm P hδ_le hδ0 hP htie x
  have hc := OperatorField.riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g 4 4 2 x
    ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T).toSection x)
    ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection x)
  rw [← OperatorField.operatorFieldComposition_toSection] at hc
  have hprod := mul_le_mul hA hD
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 4 x _)
    (sq_nonneg (2 * deTurckTermFibreConst (Module.finrank ℝ E) *
      (δ / (1 - δ))))
  calc
    _ ≤ riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g gm T).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g 4 4 x
          ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection x) := by
      simpa only [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient, gm] using hc
    _ ≤ (2 * deTurckTermFibreConst (Module.finrank ℝ E) *
          (δ / (1 - δ))) ^ 2 * KD := hprod
    _ ≤ (2 * deTurckTermFibreConst (Module.finrank ℝ E) *
          (δ / (1 - δ))) ^ 2 * (1 + KD) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith
    _ = (K * (δ / (1 - δ))) ^ 2 := by
      simp only [K]
      ring

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem exists_topOrderKernel_path_riemannianFiberNormSq_le :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ}, δ ≤ 1 / 3 → 0 ≤ δ →
        ∀ (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
          (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g
              (0 : SmoothCcTensor g 0 2)) δ)
          {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → ∀ x : M,
        let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x
            ((Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hδ hδZ s +
              (-2 * s : ℝ) •
                DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T).toSection x) ≤
          (K * (δ / (1 - δ) ^ 2)) ^ 2 := by
  obtain ⟨KR, hKR0, hR⟩ := exists_ricciConnectionDifferenceTopOrderCoefficient_path_riemannianFiberNormSq_le (I := I) (M := M)
  let KL := 4 * deTurckTermFibreConst (Module.finrank ℝ E)
  let K0 := 2 * KL ^ 2 + 8 * KR ^ 2
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨Real.sqrt K0, Real.sqrt_nonneg _, ?_⟩
  intro g T hT δ hδ_le hδ0 hδ hδZ s hs x
  dsimp only
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let r1 := δ / (1 - δ)
  let r2 := δ / (1 - δ) ^ 2
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  have hr1 : 0 ≤ r1 := div_nonneg hδ0 (by linarith)
  have hr2 : 0 ≤ r2 := div_nonneg hδ0 (sq_nonneg _)
  have hr12 : r1 ≤ r2 := by
    have hb : 0 < 1 - δ := by linarith
    rw [div_le_div_iff₀ hb (sq_pos_of_pos hb)]
    nlinarith [mul_nonneg (sq_nonneg δ) (le_of_lt hb)]
  have hL := lieDecomposition2_cap (I := I) (M := M)
    g T hδ_lt hδ0 hδ hδZ hs x
  have hR1 := hR g T hT hδ_le hδ0 hδ hδZ hs x
  have hR2 := hR1.trans (pow_le_pow_left₀
    (mul_nonneg hKR0 hr1) (mul_le_mul_of_nonneg_left hr12 hKR0) 2)
  have hRs : riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (((-2 * s : ℝ) •
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T).toSection x) ≤
        4 * (KR * r2) ^ 2 := by
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul]
    calc
      (-2 * s) ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T).toSection x) ≤
        4 * riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T).toSection x) := by
            apply mul_le_mul_of_nonneg_right
              (by nlinarith [hs.1, hs.2])
              (riemannianFiberNormSq_nonneg
                (I := I) (M := M) g 4 2 x _)
      _ ≤ 4 * (KR * r2) ^ 2 :=
        mul_le_mul_of_nonneg_left hR2 (by norm_num)
  have hsum := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 4 2 x
    ((Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2 (I := I) (M := M) g T hδ hδZ s).toSection x)
    (((-2 * s : ℝ) •
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient (I := I) (M := M) g gm T).toSection x)
  have htarget : (Real.sqrt K0 * r2) ^ 2 = K0 * r2 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK0]
  rw [htarget]
  dsimp only [KL, K0, r1, r2] at hL hR2 hRs ⊢
  simp only [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add,
    Pi.add_apply] at hsum ⊢
  linarith

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Coefficients

end
