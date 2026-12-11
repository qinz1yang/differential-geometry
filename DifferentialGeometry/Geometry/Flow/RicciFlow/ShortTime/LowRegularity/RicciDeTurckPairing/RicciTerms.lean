module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferencePairingBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricComparisonSlotBound

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.DerivativePairingBounds
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.FrameContractionLinearity
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.FrameContractionJetBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.InputSlotSymmetrization
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.CoefficientBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.DerivativePairingBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetDifference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.CoefficientBounds

@[expose] public section

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing

open DifferentialGeometry.Analysis (sq_add_sq_le_sq_add_of_nonneg)
open DifferentialGeometry.Geometry.Connection.OperatorField (ccOperatorFieldComp operatorFieldComposition_sub_left ccOperatorFieldComp_sub_right)
open DifferentialGeometry.Analysis.Spectral (ccInputSlotSymm ccInputSlotSymm_sub ccSlotSwapField covGrad_sub metricComparisonEndomorphismField permCoeff pureTrace pureTrace_toSection ricciConnectionDifferenceQuadraticTerm ricciConnectionDifferenceQuadraticKernel rsDomDomCongr)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (ccTensorToHs ccTensorToHs_smul)
open DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral (slotExtend)
open DifferentialGeometry.Analysis.Calculus.CovariantDerivative.OperatorApplication (slotExtendIter)
open DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral (slotExtend_sub)

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem exists_connectionDifferenceSection_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨C0, C1, hC0, hC1, hpair⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_connectionSecondOrder_difference_tame_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  let B : ℝ → ℝ := fun R => C0 R + C1 R
  refine ⟨B, fun R hR => add_nonneg (hC0 R hR) (hC1 R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hraw := hpair gT gU T U hT hU hTtie hUtie
    hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hc0 := hC0 R hR
  have hc1 := hC1 R hR
  have hold : 0 ≤ C0 R * D3 + C1 R * D2 + C1 R * A * D2 :=
    add_nonneg (add_nonneg (mul_nonneg hc0 hD3) (mul_nonneg hc1 hD2))
      (mul_nonneg (mul_nonneg hc1 hA) hD2)
  have hlin :
      C0 R * D3 + C1 R * D2 + C1 R * A * D2 ≤
        B R * (D3 + D2 + A * D2) := by
    dsimp only [B]
    nlinarith only [mul_nonneg hc0 hD2,
      mul_nonneg hc0 (mul_nonneg hA hD2),
      mul_nonneg hc1 hD3]
  exact hraw.trans (pow_le_pow_left₀ hold hlin 2)

private theorem exists_connectionDifferenceContrInsertionInnerField_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gT -
            connectionDifferenceContrInsertionInnerField (I := I) g gU) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨C, hC, hsec⟩ :=
    exists_connectionDifferenceSection_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  let B : ℝ → ℝ := fun R => 3 * C R
  refine ⟨B, fun R hR => mul_nonneg (by norm_num) (hC R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hs := hsec gT gU T U hT hU hTtie hUtie
    hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  rw [connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend
      (I := I) (M := M) g gT,
    connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend
      (I := I) (M := M) g gU,
    ← reindexCoefficientInputSlots_sub (I := I) (M := M) g,
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g,
    ← slotExtend_sub]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 1 2
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g)) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _
    _ = 3 * covariantJetNormSq (I := I) (M := M) g 2
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g) := by rw [hDim]; norm_num
    _ ≤ 3 * (C R * (D3 + D2 + A * D2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ (B R * (D3 + D2 + A * D2)) ^ 2 := by
      simp only [B]
      nlinarith only [sq_nonneg (C R * (D3 + D2 + A * D2))]

private theorem exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gT -
            TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨C, hC, hsec⟩ :=
    exists_connectionDifferenceSection_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  let B : ℝ → ℝ := fun R => 3 * C R
  refine ⟨B, fun R hR => mul_nonneg (by norm_num) (hC R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hs := hsec gT gU T U hT hU hTtie hUtie
    hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  rw [TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
      (I := I) (M := M) g gT,
    TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
      (I := I) (M := M) g gU,
    ← reindexCoefficientInputSlots_sub (I := I) (M := M) g,
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g,
    ← slotExtend_sub, ← slotExtend_sub]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotExtend (I := I) (M := M) g 2 3
          (slotExtend (I := I) (M := M) g 1 2
            (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
              ConnectionDifference.connectionDifferenceSection (I := I) gU g))) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (slotExtend (I := I) (M := M) g 1 2
            (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
              ConnectionDifference.connectionDifferenceSection (I := I) gU g)) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 3 _
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          covariantJetNormSq (I := I) (M := M) g 2
            (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
              ConnectionDifference.connectionDifferenceSection (I := I) gU g)) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 _)
        (Nat.cast_nonneg _)
    _ = 9 * covariantJetNormSq (I := I) (M := M) g 2
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g) := by
      rw [hDim]
      ring
    _ ≤ 9 * (C R * (D3 + D2 + A * D2)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = (B R * (D3 + D2 + A * D2)) ^ 2 := by
      simp only [B]
      ring

private def ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo : Equiv.Perm (Fin 4) :=
  ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_swapBlocks : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_cycleZeroThreeTwo : Equiv.Perm (Fin 4) :=
  ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_cycleZeroOneTwo : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_swapZeroTwo : Equiv.Perm (Fin 4) :=
  ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_swapZeroOne : Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

private def ricciQuadraticConnectionPermutation_rotateInputs : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

private noncomputable def ricciQuadraticConnectionInner
    (g gm : SmoothRiemannianMetric I M) (ρ : Equiv.Perm (Fin 3)) :
    SmoothCcTensor g 2 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 3 3
    (permCoeff (I := I) (M := M) g ρ)
    (connectionDifferenceContrInsertionInnerField (I := I) g gm)

private noncomputable def ricciQuadraticConnectionBlock
    (g gm : SmoothRiemannianMetric I M) (pm : Equiv.Perm (Fin 4))
    (Z : SmoothCcTensor g 2 3) : SmoothCcTensor g 2 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 4 4
    (permCoeff (I := I) (M := M) g pm)
    (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
      (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm) Z)

private noncomputable def ricciQuadraticConnectionBlockSum
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 4 :=
  ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo
          (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroOne) +
        DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapBlocks
            (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroOne))
          innerContractionInputSwap +
        ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroThreeTwo
          (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_rotateInputs) +
        DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
            (connectionDifferenceContrInsertionInnerField (I := I) g gm))
          innerContractionInputSwap +
        ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroOneTwo
          (connectionDifferenceContrInsertionInnerField (I := I) g gm) +
        DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroTwo
            (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_rotateInputs))
          innerContractionInputSwap

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem ricciQuadraticConnectionKernel_eq_block_sum (g gm : SmoothRiemannianMetric I M) :
    ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gm =
      ricciQuadraticConnectionBlockSum (I := I) (M := M) g gm := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  unfold ricciConnectionDifferenceQuadraticKernel ricciQuadraticConnectionBlockSum
  rfl

private noncomputable def ricciQuadraticConnectionJetCap
    (g : SmoothRiemannianMetric I M) : ℝ :=
  covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapBlocks) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeTwo) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneTwo) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroTwo) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroOne) +
    covariantJetNormSq (I := I) (M := M) g 2
      (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_rotateInputs)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem ricciQuadraticConnectionJetCap_nonneg (g : SmoothRiemannianMetric I M) :
    0 ≤ ricciQuadraticConnectionJetCap (I := I) (M := M) g := by
  unfold ricciQuadraticConnectionJetCap
  have h1 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo)
  have h2 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapBlocks)
  have h3 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeTwo)
  have h4 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo)
  have h5 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneTwo)
  have h6 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroTwo)
  have h7 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroOne)
  have h8 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_rotateInputs)
  linarith

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem covariantJetNormSq_permCoeff_four_le_ricciQuadraticConnectionJetCap
    (g : SmoothRiemannianMetric I M) (pm : Equiv.Perm (Fin 4))
    (hpm : pm = ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapBlocks ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroThreeTwo ∨
      pm = ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapZeroTwo) :
    covariantJetNormSq (I := I) (M := M) g 2
        (permCoeff (I := I) (M := M) g pm) ≤
      ricciQuadraticConnectionJetCap (I := I) (M := M) g := by
  have h1 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo)
  have h2 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapBlocks)
  have h3 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeTwo)
  have h4 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo)
  have h5 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneTwo)
  have h6 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroTwo)
  have h7 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroOne)
  have h8 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_rotateInputs)
  unfold ricciQuadraticConnectionJetCap
  rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem covariantJetNormSq_permCoeff_three_le_ricciQuadraticConnectionJetCap
    (g : SmoothRiemannianMetric I M) (ρ : Equiv.Perm (Fin 3))
    (hρ : ρ = ricciQuadraticConnectionPermutation_swapZeroOne ∨ ρ = ricciQuadraticConnectionPermutation_rotateInputs) :
    covariantJetNormSq (I := I) (M := M) g 2
        (permCoeff (I := I) (M := M) g ρ) ≤
      ricciQuadraticConnectionJetCap (I := I) (M := M) g := by
  have h1 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo)
  have h2 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapBlocks)
  have h3 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroThreeTwo)
  have h4 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo)
  have h5 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_cycleZeroOneTwo)
  have h6 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroTwo)
  have h7 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_swapZeroOne)
  have h8 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g ricciQuadraticConnectionPermutation_rotateInputs)
  unfold ricciQuadraticConnectionJetCap
  rcases hρ with rfl | rfl <;> linarith

private theorem exists_ricciQuadraticConnectionBlock_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M) (pm : Equiv.Perm (Fin 4))
        (Z : SmoothCcTensor g 2 3),
        covariantJetNormSq (I := I) (M := M) g 2
            (ricciQuadraticConnectionBlock (I := I) (M := M) g gm pm Z) ≤
          C * (covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g pm) *
            (covariantJetNormSq (I := I) (M := M) g 2
                (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm) *
              covariantJetNormSq (I := I) (M := M) g 2 Z)) := by
  obtain ⟨C₄, hC₄, h₄⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 4
  obtain ⟨C₃, hC₃, h₃⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 4
  refine ⟨C₄ * C₃, mul_nonneg hC₄ hC₃, ?_⟩
  intro gm pm Z
  change covariantJetNormSq (I := I) (M := M) g 2
      (ccOperatorFieldComp (I := I) (M := M) g 2 4 4
        (permCoeff (I := I) (M := M) g pm)
        (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm) Z)) ≤ _
  refine (h₄ _ _).trans ?_
  have hz := h₃ (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm) Z
  exact (mul_le_mul_of_nonneg_left hz
    (mul_nonneg hC₄
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
        (permCoeff (I := I) (M := M) g pm)))).trans_eq (by ring)

private theorem exists_ricciQuadraticConnectionBlock_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gT gU : SmoothRiemannianMetric I M) (pm : Equiv.Perm (Fin 4))
        (ZT ZU : SmoothCcTensor g 2 3),
        covariantJetNormSq (I := I) (M := M) g 2
            (ricciQuadraticConnectionBlock (I := I) (M := M) g gT pm ZT -
              ricciQuadraticConnectionBlock (I := I) (M := M) g gU pm ZU) ≤
          C * (covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g pm) *
            (covariantJetNormSq (I := I) (M := M) g 2
                (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gT -
                  TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU) *
                covariantJetNormSq (I := I) (M := M) g 2 ZT +
              covariantJetNormSq (I := I) (M := M) g 2
                  (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU) *
                covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU))) := by
  obtain ⟨C₄, hC₄, h₄⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 4
  obtain ⟨C₃, hC₃, h₃⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 4
  refine ⟨2 * C₄ * C₃, by positivity, ?_⟩
  intro gT gU pm ZT ZU
  let OT := TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gT
  let OU := TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU
  let X := ccOperatorFieldComp (I := I) (M := M) g 2 3 4 (OT - OU) ZT
  let Y := ccOperatorFieldComp (I := I) (M := M) g 2 3 4 OU (ZT - ZU)
  have hinner :
      ccOperatorFieldComp (I := I) (M := M) g 2 3 4 OT ZT -
          ccOperatorFieldComp (I := I) (M := M) g 2 3 4 OU ZU =
        X + Y := by
    simp only [X, Y, OT, OU, operatorFieldComposition_sub_left, DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right]
    module
  have hsub :
      ricciQuadraticConnectionBlock (I := I) (M := M) g gT pm ZT -
          ricciQuadraticConnectionBlock (I := I) (M := M) g gU pm ZU =
        ccOperatorFieldComp (I := I) (M := M) g 2 4 4
          (permCoeff (I := I) (M := M) g pm) (X + Y) := by
    change
      ccOperatorFieldComp (I := I) (M := M) g 2 4 4
            (permCoeff (I := I) (M := M) g pm)
            (ccOperatorFieldComp (I := I) (M := M) g 2 3 4 OT ZT) -
          ccOperatorFieldComp (I := I) (M := M) g 2 4 4
            (permCoeff (I := I) (M := M) g pm)
            (ccOperatorFieldComp (I := I) (M := M) g 2 3 4 OU ZU) =
        _
    rw [← DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right, hinner]
  have hx :
      covariantJetNormSq (I := I) (M := M) g 2 X ≤
        C₃ * (covariantJetNormSq (I := I) (M := M) g 2 (OT - OU) *
          covariantJetNormSq (I := I) (M := M) g 2 ZT) := by
    simpa only [X, mul_assoc] using h₃ (OT - OU) ZT
  have hy :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        C₃ * (covariantJetNormSq (I := I) (M := M) g 2 OU *
          covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU)) := by
    simpa only [Y, mul_assoc] using h₃ OU (ZT - ZU)
  have hxy :
      covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤
        2 * C₃ *
          (covariantJetNormSq (I := I) (M := M) g 2 (OT - OU) *
              covariantJetNormSq (I := I) (M := M) g 2 ZT +
            covariantJetNormSq (I := I) (M := M) g 2 OU *
              covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU)) := by
    refine (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y).trans ?_
    linarith
  rw [hsub]
  refine (h₄ _ _).trans ?_
  have hp0 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (permCoeff (I := I) (M := M) g pm)
  exact (mul_le_mul_of_nonneg_left hxy (mul_nonneg hC₄ hp0)).trans_eq
    (by simp only [OT, OU]; ring)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem covariantJetNormSq_ricciQuadraticConnectionKernel_sum_le
    (g : SmoothRiemannianMetric I M)
    (Y0 Y1 Y2 Y3 Y4 Y5 : SmoothCcTensor g 2 4)
    (Q : ℝ)
    (h0 : covariantJetNormSq (I := I) (M := M) g 2 Y0 ≤ Q)
    (h1 : covariantJetNormSq (I := I) (M := M) g 2 Y1 ≤ Q)
    (h2 : covariantJetNormSq (I := I) (M := M) g 2 Y2 ≤ Q)
    (h3 : covariantJetNormSq (I := I) (M := M) g 2 Y3 ≤ Q)
    (h4 : covariantJetNormSq (I := I) (M := M) g 2 Y4 ≤ Q)
    (h5 : covariantJetNormSq (I := I) (M := M) g 2 Y5 ≤ Q) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Y0 + Y1 + Y2 + Y3 + Y4 + Y5) ≤ 94 * Q := by
  have h01 :
      covariantJetNormSq (I := I) (M := M) g 2 (Y0 + Y1) ≤ 4 * Q :=
    (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 Y0 Y1).trans (by linarith)
  have h012 :
      covariantJetNormSq (I := I) (M := M) g 2 (Y0 + Y1 + Y2) ≤ 10 * Q :=
    (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 (Y0 + Y1) Y2).trans
      (by linarith)
  have h0123 :
      covariantJetNormSq (I := I) (M := M) g 2 (Y0 + Y1 + Y2 + Y3) ≤ 22 * Q :=
    (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 (Y0 + Y1 + Y2) Y3).trans
      (by linarith)
  have h01234 :
      covariantJetNormSq (I := I) (M := M) g 2
          (Y0 + Y1 + Y2 + Y3 + Y4) ≤ 46 * Q :=
    (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 (Y0 + Y1 + Y2 + Y3) Y4).trans
      (by linarith)
  exact
    (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2
      (Y0 + Y1 + Y2 + Y3 + Y4) Y5).trans (by linarith)

private theorem exists_ricciQuadraticConnectionKernel_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gm) ≤
        (B R * (1 + A) ^ 2) ^ 2 := by
  obtain ⟨Cb, hCb, hblk⟩ :=
    exists_ricciQuadraticConnectionBlock_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Ci, hCi, hinnApp⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 3
  obtain ⟨Bo, hBo, hout⟩ :=
    RicciDeTurckPairing.exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Bi, hBi, hinn⟩ :=
    RicciDeTurckPairing.exists_connectionDifferenceInsertionInnerDerivativeCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  let P : ℝ := ricciQuadraticConnectionJetCap (I := I) (M := M) g
  let KZ : ℝ → ℝ := fun R => (1 + Ci * P) * Bi R ^ 2
  let L : ℝ → ℝ := fun R => 94 * Cb * P * (Bo R ^ 2 * KZ R)
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hP : 0 ≤ P := ricciQuadraticConnectionJetCap_nonneg (I := I) (M := M) g
  have hKZ : ∀ R : ℝ, 0 ≤ R → 0 ≤ KZ R := by
    intro R hR
    exact mul_nonneg
      (add_nonneg (by norm_num) (mul_nonneg hCi hP))
      (sq_nonneg (Bi R))
  have hL : ∀ R : ℝ, 0 ≤ R → 0 ≤ L R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hCb) hP)
      (mul_nonneg (sq_nonneg (Bo R)) (hKZ R hR))
  refine ⟨B, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro gm T hT htie δ hδ_le hδ0 hδT hδZ
    R A hR hA hT2 hT3
  let S : ℝ := (1 + A) ^ 2
  let Q : ℝ := Cb * (P * ((Bo R ^ 2 * S) * (KZ R * S)))
  have hS : 0 ≤ S := sq_nonneg _
  have hO :
      covariantJetNormSq (I := I) (M := M) g 2
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm) ≤
        Bo R ^ 2 * S := by
    calc
      _ ≤ (Bo R * (1 + A)) ^ 2 :=
        hout gm T hT htie hδ_le hδ0 hδT hδZ
          R A hR hA hT2 hT3
      _ = Bo R ^ 2 * S := by simp only [S]; ring
  have hI :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gm) ≤
        Bi R ^ 2 * S := by
    calc
      _ ≤ (Bi R * (1 + A)) ^ 2 :=
        hinn gm T hT htie hδ_le hδ0 hδT hδZ
          R A hR hA hT2 hT3
      _ = Bi R ^ 2 * S := by simp only [S]; ring
  have hZdir :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gm) ≤
        KZ R * S := by
    refine hI.trans ?_
    simp only [KZ]
    have hcp : 0 ≤ Ci * P := mul_nonneg hCi hP
    have hz : 0 ≤ Bi R ^ 2 * S :=
      mul_nonneg (sq_nonneg _) hS
    nlinarith only [hcp, hz]
  have hZinn : ∀ ρ : Equiv.Perm (Fin 3),
      (ρ = ricciQuadraticConnectionPermutation_swapZeroOne ∨ ρ = ricciQuadraticConnectionPermutation_rotateInputs) →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticConnectionInner (I := I) (M := M) g gm ρ) ≤
        KZ R * S := by
    intro ρ hρ
    have hpρ := covariantJetNormSq_permCoeff_three_le_ricciQuadraticConnectionJetCap (I := I) (M := M) g ρ hρ
    have hraw := hinnApp
      (permCoeff (I := I) (M := M) g ρ)
      (connectionDifferenceContrInsertionInnerField (I := I) g gm)
    change covariantJetNormSq (I := I) (M := M) g 2
        (ricciQuadraticConnectionInner (I := I) (M := M) g gm ρ) ≤ _ at hraw ⊢
    refine hraw.trans ?_
    have hmul :
        Ci * covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g ρ) *
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceContrInsertionInnerField (I := I) g gm) ≤
          Ci * P * (Bi R ^ 2 * S) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpρ hCi) hI
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (mul_nonneg hCi hP)
    refine hmul.trans ?_
    simp only [KZ]
    have hz : 0 ≤ Bi R ^ 2 * S :=
      mul_nonneg (sq_nonneg _) hS
    nlinarith only [mul_nonneg hCi hP, hz]
  have hQ : 0 ≤ Q := by
    exact mul_nonneg hCb
      (mul_nonneg hP
        (mul_nonneg
          (mul_nonneg (sq_nonneg _) hS)
          (mul_nonneg (hKZ R hR) hS)))
  have hblkQ : ∀ (pm : Equiv.Perm (Fin 4)),
      (pm = ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapBlocks ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroThreeTwo ∨
        pm = ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapZeroTwo) →
      ∀ Z : SmoothCcTensor g 2 3,
      covariantJetNormSq (I := I) (M := M) g 2 Z ≤ KZ R * S →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gm pm Z) ≤ Q := by
    intro pm hpm Z hZ
    have hp := covariantJetNormSq_permCoeff_four_le_ricciQuadraticConnectionJetCap (I := I) (M := M) g pm hpm
    refine (hblk gm pm Z).trans ?_
    have hprod :
        covariantJetNormSq (I := I) (M := M) g 2
              (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm) *
            covariantJetNormSq (I := I) (M := M) g 2 Z ≤
          (Bo R ^ 2 * S) * (KZ R * S) :=
      mul_le_mul hO hZ
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g Z)
        (mul_nonneg (sq_nonneg _) hS)
    have hmid :
        covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g pm) *
            (covariantJetNormSq (I := I) (M := M) g 2
                (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm) *
              covariantJetNormSq (I := I) (M := M) g 2 Z) ≤
          P * ((Bo R ^ 2 * S) * (KZ R * S)) :=
      mul_le_mul hp hprod
        (mul_nonneg
          (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
          (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g Z))
        hP
    simpa only [Q] using mul_le_mul_of_nonneg_left hmid hCb
  have hx0 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo (Or.inl rfl) _
    (hZinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
  have hx1 := hblkQ ricciQuadraticConnectionPermutation_swapBlocks (Or.inr (Or.inl rfl)) _
    (hZinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
  have hx2 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroThreeTwo (Or.inr (Or.inr (Or.inl rfl))) _
    (hZinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
  have hx3 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ hZdir
  have hx4 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroOneTwo
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _ hZdir
  have hx5 := hblkQ ricciQuadraticConnectionPermutation_swapZeroTwo
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _
    (hZinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
  rw [ricciQuadraticConnectionKernel_eq_block_sum (I := I) (M := M) g gm]
  unfold ricciQuadraticConnectionBlockSum
  set Y0 := ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroOne)
  set Y1 := DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapBlocks
      (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroOne))
    innerContractionInputSwap
  set Y2 := ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroThreeTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_rotateInputs)
  set Y3 := DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
      (connectionDifferenceContrInsertionInnerField (I := I) g gm))
    innerContractionInputSwap
  set Y4 := ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroOneTwo
    (connectionDifferenceContrInsertionInnerField (I := I) g gm)
  set Y5 := DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroTwo
      (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_rotateInputs))
    innerContractionInputSwap
  have hY1 : covariantJetNormSq (I := I) (M := M) g 2 Y1 ≤ Q := by
    rw [show Y1 = DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
      (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapBlocks
        (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroOne))
      innerContractionInputSwap by rfl,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx1
  have hY3 : covariantJetNormSq (I := I) (M := M) g 2 Y3 ≤ Q := by
    rw [show Y3 = DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
      (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
        (connectionDifferenceContrInsertionInnerField (I := I) g gm))
      innerContractionInputSwap by rfl,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx3
  have hY5 : covariantJetNormSq (I := I) (M := M) g 2 Y5 ≤ Q := by
    rw [show Y5 = DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
      (ricciQuadraticConnectionBlock (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_swapZeroTwo
        (ricciQuadraticConnectionInner (I := I) (M := M) g gm ricciQuadraticConnectionPermutation_rotateInputs))
      innerContractionInputSwap by rfl,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx5
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 2
          (Y0 + Y1 + Y2 + Y3 + Y4 + Y5) ≤ 94 * Q :=
    covariantJetNormSq_ricciQuadraticConnectionKernel_sum_le (I := I) (M := M) g Y0 Y1 Y2 Y3 Y4 Y5
      Q hx0 hY1 hx2 hY3 hx4 hY5
  refine hsum.trans (le_of_eq ?_)
  have hBsq : B R ^ 2 = L R := by
    simpa only [B] using Real.sq_sqrt (hL R hR)
  simp only [Q, S]
  rw [mul_pow, hBsq]
  ring

private theorem exists_ricciQuadraticConnectionKernel_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gT -
            ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gU) ≤
        (B R * (1 + A) * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨Cb, hCb, hblk⟩ :=
    exists_ricciQuadraticConnectionBlock_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Ci, hCi, hinnApp⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 3 3
  obtain ⟨Bo, hBo, houtB⟩ :=
    RicciDeTurckPairing.exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Bi, hBi, hinnB⟩ :=
    RicciDeTurckPairing.exists_connectionDifferenceInsertionInnerDerivativeCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Bod, hBod, houtD⟩ :=
    exists_connectionDifferenceContravariantInsertionField_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bid, hBid, hinnD⟩ :=
    exists_connectionDifferenceContrInsertionInnerField_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let P : ℝ := ricciQuadraticConnectionJetCap (I := I) (M := M) g
  let KZ : ℝ → ℝ := fun R => (1 + Ci * P) * Bi R ^ 2
  let KD : ℝ → ℝ := fun R => (1 + Ci * P) * Bid R ^ 2
  let L : ℝ → ℝ := fun R =>
    94 * Cb * P * (Bod R ^ 2 * KZ R + Bo R ^ 2 * KD R)
  let B : ℝ → ℝ := fun R => Real.sqrt (L R)
  have hP : 0 ≤ P := ricciQuadraticConnectionJetCap_nonneg (I := I) (M := M) g
  have hfac : 0 ≤ 1 + Ci * P :=
    add_nonneg (by norm_num) (mul_nonneg hCi hP)
  have hKZ : ∀ R : ℝ, 0 ≤ KZ R :=
    fun R => mul_nonneg hfac (sq_nonneg _)
  have hKD : ∀ R : ℝ, 0 ≤ KD R :=
    fun R => mul_nonneg hfac (sq_nonneg _)
  have hL : ∀ R : ℝ, 0 ≤ L R := by
    intro R
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hCb) hP)
      (add_nonneg
        (mul_nonneg (sq_nonneg _) (hKZ R))
        (mul_nonneg (sq_nonneg _) (hKD R)))
  refine ⟨B, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  let S : ℝ := (1 + A) ^ 2
  let D : ℝ := (D3 + D2 + A * D2) ^ 2
  let Q : ℝ := Cb * (P *
    ((Bod R ^ 2 * D) * (KZ R * S) +
      (Bo R ^ 2 * S) * (KD R * D)))
  have hS : 0 ≤ S := sq_nonneg _
  have hD : 0 ≤ D := sq_nonneg _
  have hOTU :
      covariantJetNormSq (I := I) (M := M) g 2
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gT -
            TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU) ≤
        Bod R ^ 2 * D := by
    calc
      _ ≤ (Bod R * (D3 + D2 + A * D2)) ^ 2 :=
        houtD gT gU T U hT hU hTtie hUtie
          hδ_le hδ0 hδT hδ_le hδ0 hδU
          R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
      _ = Bod R ^ 2 * D := by simp only [D]; ring
  have hOU :
      covariantJetNormSq (I := I) (M := M) g 2
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU) ≤
        Bo R ^ 2 * S := by
    calc
      _ ≤ (Bo R * (1 + A)) ^ 2 :=
        houtB gU U hU hUtie hδ_le hδ0 hδU hδZ
          R A hR hA hU2 hU3
      _ = Bo R ^ 2 * S := by simp only [S]; ring
  have hIT :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gT) ≤
        Bi R ^ 2 * S := by
    calc
      _ ≤ (Bi R * (1 + A)) ^ 2 :=
        hinnB gT T hT hTtie hδ_le hδ0 hδT hδZ
          R A hR hA hT2 hT3
      _ = Bi R ^ 2 * S := by simp only [S]; ring
  have hITU :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gT -
            connectionDifferenceContrInsertionInnerField (I := I) g gU) ≤
        Bid R ^ 2 * D := by
    calc
      _ ≤ (Bid R * (D3 + D2 + A * D2)) ^ 2 :=
        hinnD gT gU T U hT hU hTtie hUtie
          hδ_le hδ0 hδT hδ_le hδ0 hδU
          R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
      _ = Bid R ^ 2 * D := by simp only [D]; ring
  have hZTdir :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gT) ≤
        KZ R * S := by
    refine hIT.trans ?_
    simp only [KZ]
    have hz : 0 ≤ Bi R ^ 2 * S :=
      mul_nonneg (sq_nonneg _) hS
    calc
      Bi R ^ 2 * S = 1 * (Bi R ^ 2 * S) := (one_mul _).symm
      _ ≤ (1 + Ci * P) * (Bi R ^ 2 * S) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hCi hP)) hz
      _ = (1 + Ci * P) * Bi R ^ 2 * S := by ring
  have hZDdir :
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceContrInsertionInnerField (I := I) g gT -
            connectionDifferenceContrInsertionInnerField (I := I) g gU) ≤
        KD R * D := by
    refine hITU.trans ?_
    simp only [KD]
    have hz : 0 ≤ Bid R ^ 2 * D :=
      mul_nonneg (sq_nonneg _) hD
    calc
      Bid R ^ 2 * D = 1 * (Bid R ^ 2 * D) := (one_mul _).symm
      _ ≤ (1 + Ci * P) * (Bid R ^ 2 * D) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hCi hP)) hz
      _ = (1 + Ci * P) * Bid R ^ 2 * D := by ring
  have hZTinn : ∀ ρ : Equiv.Perm (Fin 3),
      (ρ = ricciQuadraticConnectionPermutation_swapZeroOne ∨ ρ = ricciQuadraticConnectionPermutation_rotateInputs) →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticConnectionInner (I := I) (M := M) g gT ρ) ≤
        KZ R * S := by
    intro ρ hρ
    have hpρ := covariantJetNormSq_permCoeff_three_le_ricciQuadraticConnectionJetCap (I := I) (M := M) g ρ hρ
    have hraw := hinnApp
      (permCoeff (I := I) (M := M) g ρ)
      (connectionDifferenceContrInsertionInnerField (I := I) g gT)
    change covariantJetNormSq (I := I) (M := M) g 2
        (ricciQuadraticConnectionInner (I := I) (M := M) g gT ρ) ≤ _ at hraw ⊢
    refine hraw.trans ?_
    have hmul :
        Ci * covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g ρ) *
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceContrInsertionInnerField (I := I) g gT) ≤
          Ci * P * (Bi R ^ 2 * S) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpρ hCi) hIT
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (mul_nonneg hCi hP)
    refine hmul.trans ?_
    simp only [KZ]
    have hz : 0 ≤ Bi R ^ 2 * S :=
      mul_nonneg (sq_nonneg _) hS
    calc
      Ci * P * (Bi R ^ 2 * S) ≤ (1 + Ci * P) * (Bi R ^ 2 * S) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left zero_le_one) hz
      _ = (1 + Ci * P) * Bi R ^ 2 * S := by ring
  have hZDinn : ∀ ρ : Equiv.Perm (Fin 3),
      (ρ = ricciQuadraticConnectionPermutation_swapZeroOne ∨ ρ = ricciQuadraticConnectionPermutation_rotateInputs) →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticConnectionInner (I := I) (M := M) g gT ρ -
            ricciQuadraticConnectionInner (I := I) (M := M) g gU ρ) ≤
        KD R * D := by
    intro ρ hρ
    have hpρ := covariantJetNormSq_permCoeff_three_le_ricciQuadraticConnectionJetCap (I := I) (M := M) g ρ hρ
    have heq :
        ricciQuadraticConnectionInner (I := I) (M := M) g gT ρ -
            ricciQuadraticConnectionInner (I := I) (M := M) g gU ρ =
          ccOperatorFieldComp (I := I) (M := M) g 2 3 3
            (permCoeff (I := I) (M := M) g ρ)
            (connectionDifferenceContrInsertionInnerField (I := I) g gT -
              connectionDifferenceContrInsertionInnerField (I := I) g gU) := by
      simp only [ricciQuadraticConnectionInner]
      rw [DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right]
    rw [heq]
    refine (hinnApp _ _).trans ?_
    have hmul :
        Ci * covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g ρ) *
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceContrInsertionInnerField (I := I) g gT -
                connectionDifferenceContrInsertionInnerField (I := I) g gU) ≤
          Ci * P * (Bid R ^ 2 * D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpρ hCi) hITU
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (mul_nonneg hCi hP)
    refine hmul.trans ?_
    simp only [KD]
    have hz : 0 ≤ Bid R ^ 2 * D :=
      mul_nonneg (sq_nonneg _) hD
    calc
      Ci * P * (Bid R ^ 2 * D) ≤ (1 + Ci * P) * (Bid R ^ 2 * D) :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left zero_le_one) hz
      _ = (1 + Ci * P) * Bid R ^ 2 * D := by ring
  have hQ : 0 ≤ Q := by
    exact mul_nonneg hCb
      (mul_nonneg hP
        (add_nonneg
          (mul_nonneg
            (mul_nonneg (sq_nonneg _) hD)
            (mul_nonneg (hKZ R) hS))
          (mul_nonneg
            (mul_nonneg (sq_nonneg _) hS)
            (mul_nonneg (hKD R) hD))))
  have hblkQ : ∀ (pm : Equiv.Perm (Fin 4)),
      (pm = ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapBlocks ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroThreeTwo ∨
        pm = ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo ∨ pm = ricciQuadraticConnectionPermutation_cycleZeroOneTwo ∨ pm = ricciQuadraticConnectionPermutation_swapZeroTwo) →
      ∀ ZT ZU : SmoothCcTensor g 2 3,
      covariantJetNormSq (I := I) (M := M) g 2 ZT ≤ KZ R * S →
      covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU) ≤ KD R * D →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gT pm ZT -
            ricciQuadraticConnectionBlock (I := I) (M := M) g gU pm ZU) ≤ Q := by
    intro pm hpm ZT ZU hZT hZD
    have hp := covariantJetNormSq_permCoeff_four_le_ricciQuadraticConnectionJetCap (I := I) (M := M) g pm hpm
    refine (hblk gT gU pm ZT ZU).trans ?_
    have hprod1 :
        covariantJetNormSq (I := I) (M := M) g 2
              (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gT -
                TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU) *
            covariantJetNormSq (I := I) (M := M) g 2 ZT ≤
          (Bod R ^ 2 * D) * (KZ R * S) :=
      mul_le_mul hOTU hZT
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g ZT)
        (mul_nonneg (sq_nonneg _) hD)
    have hprod2 :
        covariantJetNormSq (I := I) (M := M) g 2
              (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU) *
            covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU) ≤
          (Bo R ^ 2 * S) * (KD R * D) :=
      mul_le_mul hOU hZD
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (ZT - ZU))
        (mul_nonneg (sq_nonneg _) hS)
    have hsum :
        covariantJetNormSq (I := I) (M := M) g 2
                (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gT -
                  TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU) *
              covariantJetNormSq (I := I) (M := M) g 2 ZT +
            covariantJetNormSq (I := I) (M := M) g 2
                (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU) *
              covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU) ≤
          (Bod R ^ 2 * D) * (KZ R * S) +
            (Bo R ^ 2 * S) * (KD R * D) :=
      add_le_add hprod1 hprod2
    have hmid :
        covariantJetNormSq (I := I) (M := M) g 2
              (permCoeff (I := I) (M := M) g pm) *
            (covariantJetNormSq (I := I) (M := M) g 2
                (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gT -
                  TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU) *
                covariantJetNormSq (I := I) (M := M) g 2 ZT +
              covariantJetNormSq (I := I) (M := M) g 2
                  (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gU) *
                covariantJetNormSq (I := I) (M := M) g 2 (ZT - ZU)) ≤
          P * ((Bod R ^ 2 * D) * (KZ R * S) +
            (Bo R ^ 2 * S) * (KD R * D)) :=
      mul_le_mul hp hsum
        (add_nonneg
          (mul_nonneg
            (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
            (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g ZT))
          (mul_nonneg
            (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
            (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (ZT - ZU))))
        hP
    simpa only [Q] using mul_le_mul_of_nonneg_left hmid hCb
  have hx0 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo (Or.inl rfl) _ _
    (hZTinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
    (hZDinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
  have hx1 := hblkQ ricciQuadraticConnectionPermutation_swapBlocks (Or.inr (Or.inl rfl)) _ _
    (hZTinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
    (hZDinn ricciQuadraticConnectionPermutation_swapZeroOne (Or.inl rfl))
  have hx2 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroThreeTwo (Or.inr (Or.inr (Or.inl rfl))) _ _
    (hZTinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
    (hZDinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
  have hx3 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ _
    hZTdir hZDdir
  have hx4 := hblkQ ricciQuadraticConnectionPermutation_cycleZeroOneTwo
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _ _
    hZTdir hZDdir
  have hx5 := hblkQ ricciQuadraticConnectionPermutation_swapZeroTwo
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) _ _
    (hZTinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
    (hZDinn ricciQuadraticConnectionPermutation_rotateInputs (Or.inr rfl))
  rw [ricciQuadraticConnectionKernel_eq_block_sum (I := I) (M := M) g gT,
    ricciQuadraticConnectionKernel_eq_block_sum (I := I) (M := M) g gU]
  unfold ricciQuadraticConnectionBlockSum
  let Y0 := ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapZeroOne)
  let Y1 := DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapBlocks
      (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapZeroOne))
    innerContractionInputSwap
  let Y2 := ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_cycleZeroThreeTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_rotateInputs)
  let Y3 := DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
      (connectionDifferenceContrInsertionInnerField (I := I) g gT))
    innerContractionInputSwap
  let Y4 := ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_cycleZeroOneTwo
    (connectionDifferenceContrInsertionInnerField (I := I) g gT)
  let Y5 := DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapZeroTwo
      (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_rotateInputs))
    innerContractionInputSwap
  let Z0 := ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_cycleZeroThreeOneTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapZeroOne)
  let Z1 := DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapBlocks
      (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapZeroOne))
    innerContractionInputSwap
  let Z2 := ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_cycleZeroThreeTwo
    (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_rotateInputs)
  let Z3 := DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
      (connectionDifferenceContrInsertionInnerField (I := I) g gU))
    innerContractionInputSwap
  let Z4 := ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_cycleZeroOneTwo
    (connectionDifferenceContrInsertionInnerField (I := I) g gU)
  let Z5 := DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapZeroTwo
      (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_rotateInputs))
    innerContractionInputSwap
  change covariantJetNormSq (I := I) (M := M) g 2
      ((Y0 + Y1 + Y2 + Y3 + Y4 + Y5) -
        (Z0 + Z1 + Z2 + Z3 + Z4 + Z5)) ≤ _
  have hsplit :
      (Y0 + Y1 + Y2 + Y3 + Y4 + Y5) -
          (Z0 + Z1 + Z2 + Z3 + Z4 + Z5) =
        (Y0 - Z0) + (Y1 - Z1) + (Y2 - Z2) +
          (Y3 - Z3) + (Y4 - Z4) + (Y5 - Z5) := by
    module
  rw [hsplit]
  have hY1 : covariantJetNormSq (I := I) (M := M) g 2 (Y1 - Z1) ≤ Q := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapBlocks
            (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapZeroOne))
          innerContractionInputSwap -
        DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapBlocks
            (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapZeroOne))
          innerContractionInputSwap) ≤ Q
    rw [← reindexCoefficientInputSlots_sub (I := I) (M := M) g,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx1
  have hY3 : covariantJetNormSq (I := I) (M := M) g 2 (Y3 - Z3) ≤ Q := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
            (connectionDifferenceContrInsertionInnerField (I := I) g gT))
          innerContractionInputSwap -
        DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_cycleZeroOneThreeTwo
            (connectionDifferenceContrInsertionInnerField (I := I) g gU))
          innerContractionInputSwap) ≤ Q
    rw [← reindexCoefficientInputSlots_sub (I := I) (M := M) g,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx3
  have hY5 : covariantJetNormSq (I := I) (M := M) g 2 (Y5 - Z5) ≤ Q := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_swapZeroTwo
            (ricciQuadraticConnectionInner (I := I) (M := M) g gT ricciQuadraticConnectionPermutation_rotateInputs))
          innerContractionInputSwap -
        DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
          (ricciQuadraticConnectionBlock (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_swapZeroTwo
            (ricciQuadraticConnectionInner (I := I) (M := M) g gU ricciQuadraticConnectionPermutation_rotateInputs))
          innerContractionInputSwap) ≤ Q
    rw [← reindexCoefficientInputSlots_sub (I := I) (M := M) g,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g]
    exact hx5
  have hsum :=
    covariantJetNormSq_ricciQuadraticConnectionKernel_sum_le (I := I) (M := M) g
      (Y0 - Z0) (Y1 - Z1) (Y2 - Z2)
      (Y3 - Z3) (Y4 - Z4) (Y5 - Z5)
      Q hx0 hY1 hx2 hY3 hx4 hY5
  refine hsum.trans (le_of_eq ?_)
  have hBsq : B R ^ 2 = L R := by
    simpa only [B] using Real.sq_sqrt (hL R)
  simp only [Q, S, D]
  rw [mul_pow, mul_pow, hBsq]
  ring

private theorem exists_ricciQuadraticConnectionTerm_fourthOrder_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gU) ≤
        (B0 R * (1 + A) * (D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 := by
  obtain ⟨ρb, Fb, hρb, hFb, htraceB⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_ricciCometricFourTraceCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρd, Fd, hρd, hFd, htraceD⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_ricciCometricFourTraceCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨Bk, hBk, hkerB⟩ :=
    exists_ricciQuadraticConnectionKernel_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Bd, hBd, hkerD⟩ :=
    exists_ricciQuadraticConnectionKernel_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Cj, hCj, hinterp⟩ :=
    covariantJetNormSq_three_interpolation (I := I) (M := M) g 2
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  let Cs : ℝ := Real.sqrt (2 * Ca)
  have hCs : 0 ≤ Cs := Real.sqrt_nonneg _
  have hCsSq : Cs ^ 2 = 2 * Ca := by
    simpa only [Cs] using
      Real.sq_sqrt (mul_nonneg (by norm_num) hCa)
  let α : ℝ → ℝ := fun R => Cs * Fd * Bk R
  let β : ℝ → ℝ := fun R => Cs * Fb * Bd R
  let B0 : ℝ → ℝ := fun R => 2 * α R + 4 * β R
  let B1 : ℝ → ℝ := fun R =>
    2 * α R * Cj * R + 4 * β R * Cj * R
  have hα : ∀ R : ℝ, 0 ≤ R → 0 ≤ α R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCs hFd) (hBk R hR)
  have hβ : ∀ R : ℝ, 0 ≤ R → 0 ≤ β R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCs hFb) (hBd R hR)
  refine ⟨min ρb ρd, B0, B1, lt_min hρb hρd, ?_, ?_, ?_⟩
  · intro R hR
    exact add_nonneg
      (mul_nonneg (by norm_num) (hα R hR))
      (mul_nonneg (by norm_num) (hβ R hR))
  · intro R hR
    exact add_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (hα R hR)) hCj) hR)
      (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (hβ R hR)) hCj) hR)
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 N hR hA hA4 hD2 hD3 hN
    hT2 hU2 hT4 hU4 hTU3 hTn hUn hTUn
  let X : ℝ := Cj * (R * A4)
  let Ap : ℝ := Real.sqrt X
  have hX : 0 ≤ X :=
    mul_nonneg hCj (mul_nonneg hR hA4)
  have hAp : 0 ≤ Ap := Real.sqrt_nonneg _
  have hApSq : Ap ^ 2 = X := by
    simpa only [Ap] using Real.sq_sqrt hX
  have hT3i :
      covariantJetNormSq (I := I) (M := M) g 3 T ≤ Ap ^ 2 := by
    rw [hApSq]
    exact hinterp T R A4 hR hA4 hT2 hT4
  have hU3i :
      covariantJetNormSq (I := I) (M := M) g 3 U ≤ Ap ^ 2 := by
    rw [hApSq]
    exact hinterp U R A4 hR hA4 hU2 hU4
  have hTU2 :
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D3 ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) (T - U)).trans hTU3
  have hTb :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρb :=
    hTn.trans (min_le_left _ _)
  have hUb :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρb :=
    hUn.trans (min_le_left _ _)
  have hTd :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρd :=
    hTn.trans (min_le_right _ _)
  have hUd :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρd :=
    hUn.trans (min_le_right _ _)
  let FT := TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g gT
  let FU := TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g gU
  let KT := ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gT
  let KU := ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gU
  have hFU :
      covariantJetNormSq (I := I) (M := M) g 2 FU ≤ Fb ^ 2 :=
    htraceB U gU hUtie hUb
  have hFTU :
      covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) ≤
        (Fd * N) ^ 2 := by
    refine (htraceD T U gT gU hTtie hUtie hTd hUd).trans ?_
    have hn0 := norm_nonneg
      (ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U))
    have hmul : Fd *
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤
        Fd * N := mul_le_mul_of_nonneg_left hTUn hFd
    exact pow_le_pow_left₀ (mul_nonneg hFd hn0) hmul 2
  have hKT :
      covariantJetNormSq (I := I) (M := M) g 2 KT ≤
        (Bk R * (1 + Ap) ^ 2) ^ 2 :=
    hkerB gT T hT hTtie hδ_le hδ0 hδT hδZ
      R Ap hR hAp hT2 hT3i
  have hKTU :
      covariantJetNormSq (I := I) (M := M) g 2 (KT - KU) ≤
        (Bd R * (1 + Ap) * (D3 + D3 + Ap * D3)) ^ 2 :=
    hkerD gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU hδZ
      R Ap D3 D3 hR hAp hD3 hD3 hT2 hU2 hT3i hU3i hTU2 hTU3
  have heq :
      ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gT -
          ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gU =
        ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT +
          ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU) := by
    simp only [ricciConnectionDifferenceQuadraticTerm, FT, FU, KT, KU, operatorFieldComposition_sub_left,
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right]
    module
  let x : ℝ := α R * N * (1 + Ap) ^ 2
  let y : ℝ := β R * (1 + Ap) * (D3 + D3 + Ap * D3)
  have hx0 : 0 ≤ x :=
    mul_nonneg
      (mul_nonneg (hα R hR) hN)
      (sq_nonneg _)
  have hy0 : 0 ≤ y :=
    mul_nonneg
      (mul_nonneg (hβ R hR) (add_nonneg zero_le_one hAp))
      (add_nonneg (add_nonneg hD3 hD3) (mul_nonneg hAp hD3))
  have hterm1 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT) ≤
        Ca * (Fd * N) ^ 2 * (Bk R * (1 + Ap) ^ 2) ^ 2 := by
    refine (happ (FT - FU) KT).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hFTU hCa) hKT
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g KT)
      (mul_nonneg hCa (sq_nonneg _))
  have hterm2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU)) ≤
        Ca * Fb ^ 2 *
          (Bd R * (1 + Ap) * (D3 + D3 + Ap * D3)) ^ 2 := by
    refine (happ FU (KT - KU)).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hFU hCa) hKTU
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (KT - KU))
      (mul_nonneg hCa (sq_nonneg Fb))
  rw [heq]
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT +
            ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU)) ≤
        x ^ 2 + y ^ 2 := by
    refine (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    have hx :
        2 * (Ca * (Fd * N) ^ 2 *
          (Bk R * (1 + Ap) ^ 2) ^ 2) = x ^ 2 := by
      simp only [x, α, mul_pow, hCsSq]
      ring
    have hy :
        2 * (Ca * Fb ^ 2 *
          (Bd R * (1 + Ap) * (D3 + D3 + Ap * D3)) ^ 2) =
          y ^ 2 := by
      simp only [y, β, mul_pow, hCsSq]
      ring
    rw [← hx, ← hy]
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hterm1 (by norm_num))
      (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
  refine hsum.trans ?_
  have hxy : x ^ 2 + y ^ 2 ≤ (x + y) ^ 2 :=
    sq_add_sq_le_sq_add_of_nonneg (a := x) (b := y) hx0 hy0
  refine hxy.trans ?_
  have hApLe : Ap ≤ (1 + X) / 2 := by
    rw [← hApSq]
    nlinarith only [sq_nonneg (Ap - 1)]
  have hfac1 : (1 + Ap) ^ 2 ≤ 2 * (1 + X) := by
    calc
      (1 + Ap) ^ 2 = 1 + 2 * Ap + Ap ^ 2 := by ring
      _ = 1 + 2 * Ap + X := by rw [hApSq]
      _ ≤ 2 * (1 + X) := by linarith only [hApLe]
  have hfac2 : (1 + Ap) * (2 + Ap) ≤ 4 * (1 + X) := by
    calc
      (1 + Ap) * (2 + Ap) = 2 + 3 * Ap + Ap ^ 2 := by ring
      _ = 2 + 3 * Ap + X := by rw [hApSq]
      _ ≤ 4 * (1 + X) := by linarith only [hApLe, hX]
  have hxlin :
      x ≤ 2 * α R * N + 2 * α R * Cj * R * A4 * N := by
    calc
      x ≤ α R * N * (2 * (1 + X)) :=
        mul_le_mul_of_nonneg_left hfac1
          (mul_nonneg (hα R hR) hN)
      _ = 2 * α R * N + 2 * α R * Cj * R * A4 * N := by
        simp only [X]
        ring
  have hylin :
      y ≤ 4 * β R * D3 + 4 * β R * Cj * R * A4 * D3 := by
    calc
      y = β R * ((1 + Ap) * (2 + Ap)) * D3 := by
        simp only [y]
        ring
      _ ≤ β R * (4 * (1 + X)) * D3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac2 (hβ R hR)) hD3
      _ = 4 * β R * D3 + 4 * β R * Cj * R * A4 * D3 := by
        simp only [X]
        ring
  let Z : ℝ := B0 R * (1 + A) * (D3 + D2 + N) +
    B1 R * A4 * (D3 + N)
  have hZ : 0 ≤ Z := by
    exact add_nonneg
      (mul_nonneg
        (mul_nonneg
          (add_nonneg
            (mul_nonneg (by norm_num) (hα R hR))
            (mul_nonneg (by norm_num) (hβ R hR)))
          (add_nonneg zero_le_one hA))
        (add_nonneg (add_nonneg hD3 hD2) hN))
      (mul_nonneg
        (mul_nonneg
          (add_nonneg
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (hα R hR)) hCj) hR)
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (hβ R hR)) hCj) hR))
          hA4)
        (add_nonneg hD3 hN))
  have hlin : x + y ≤ Z := by
    have hlo :
        2 * α R * N + 4 * β R * D3 ≤
          B0 R * (1 + A) * (D3 + D2 + N) := by
      have hbase : D3 ≤ D3 + D2 + N := by
        calc
          D3 ≤ D3 + (D2 + N) :=
            le_add_of_nonneg_right (add_nonneg hD2 hN)
          _ = D3 + D2 + N := by ring
      have hbaseN : N ≤ D3 + D2 + N := by
        calc
          N ≤ D2 + N := le_add_of_nonneg_left hD2
          _ ≤ D3 + (D2 + N) := le_add_of_nonneg_left hD3
          _ = D3 + D2 + N := by ring
      have hfac :
          D3 + D2 + N ≤ (1 + A) * (D3 + D2 + N) := by
        calc
          D3 + D2 + N = 1 * (D3 + D2 + N) := (one_mul _).symm
          _ ≤ (1 + A) * (D3 + D2 + N) :=
            mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right hA) (add_nonneg (add_nonneg hD3 hD2) hN)
      have hN :
          2 * α R * N ≤
            2 * α R * ((1 + A) * (D3 + D2 + N)) := by
        exact mul_le_mul_of_nonneg_left (hbaseN.trans hfac)
          (mul_nonneg (by norm_num) (hα R hR))
      have hD :
          4 * β R * D3 ≤
            4 * β R * ((1 + A) * (D3 + D2 + N)) := by
        exact mul_le_mul_of_nonneg_left (hbase.trans hfac)
          (mul_nonneg (by norm_num) (hβ R hR))
      simp only [B0]
      calc
        2 * α R * N + 4 * β R * D3 ≤
            2 * α R * ((1 + A) * (D3 + D2 + N)) +
              4 * β R * ((1 + A) * (D3 + D2 + N)) :=
          add_le_add hN hD
        _ = (2 * α R + 4 * β R) * (1 + A) *
              (D3 + D2 + N) := by ring
    have hhi :
        2 * α R * Cj * R * A4 * N +
            4 * β R * Cj * R * A4 * D3 ≤
          B1 R * A4 * (D3 + N) := by
      have hc1 :
          0 ≤ 2 * α R * Cj * R * A4 * D3 := by
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (hα R hR)) hCj) hR)
              hA4)
          hD3
      have hc2 :
          0 ≤ 4 * β R * Cj * R * A4 * N := by
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (hβ R hR)) hCj) hR)
              hA4)
          hN
      simp only [B1]
      calc
        2 * α R * Cj * R * A4 * N +
            4 * β R * Cj * R * A4 * D3 ≤
          2 * α R * Cj * R * A4 * N +
              4 * β R * Cj * R * A4 * D3 +
            (2 * α R * Cj * R * A4 * D3 +
              4 * β R * Cj * R * A4 * N) :=
          le_add_of_nonneg_right (add_nonneg hc1 hc2)
        _ = (2 * α R * Cj * R + 4 * β R * Cj * R) * A4 * (D3 + N) := by
          ring
    calc
      x + y ≤
          (2 * α R * N + 2 * α R * Cj * R * A4 * N) +
            (4 * β R * D3 + 4 * β R * Cj * R * A4 * D3) :=
        add_le_add hxlin hylin
      _ =
          (2 * α R * N + 4 * β R * D3) +
            (2 * α R * Cj * R * A4 * N +
              4 * β R * Cj * R * A4 * D3) := by ring
      _ ≤
          B0 R * (1 + A) * (D3 + D2 + N) +
            B1 R * A4 * (D3 + N) :=
        add_le_add hlo hhi
      _ = Z := rfl
  exact pow_le_pow_left₀ (add_nonneg hx0 hy0) hlin 2

private theorem ricciConnectionDerivativeTerm_fourthOrder_scalar_bound
    (Sm Sg Sd Su Bd Be Bed Cj R A A4 D2 D3 Ap : ℝ)
    (hSm : 0 ≤ Sm) (hSg : 0 ≤ Sg) (hSd : 0 ≤ Sd) (hSu : 0 ≤ Su)
    (hBd : 0 ≤ Bd) (hBe : 0 ≤ Be) (hBed : 0 ≤ Bed)
    (hCj : 0 ≤ Cj) (hR : 0 ≤ R) (hA : 0 ≤ A) (hA4 : 0 ≤ A4)
    (hD2 : 0 ≤ D2) (hD3 : 0 ≤ D3)
    (hApSq : Ap ^ 2 = Cj * (R * A4)) :
    2 * (Sm * (Sg * Bd * Ap * (2 + Ap) * D3 +
          Sg * Sd * (1 + Ap) * D3) * Be +
        Sm * (Su * (1 + Ap) * Ap) * Bed * D3) ≤
      (4 * Sm * (Sg * (Bd + Sd) * Be + Su * Bed)) *
          (1 + A) * (D3 + D2) +
        ((4 * Sm * (Sg * (Bd + Sd) * Be + Su * Bed)) * Cj * R) * A4 * D3 := by
  let X : ℝ := Cj * (R * A4)
  let K : ℝ := 4 * Sm * (Sg * (Bd + Sd) * Be + Su * Bed)
  let L : ℝ := Sg * Bd * Be
  let Q : ℝ := Sg * Sd * Be
  let W : ℝ := Su * Bed
  have hX : 0 ≤ X := mul_nonneg hCj (mul_nonneg hR hA4)
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg hSg hBd) hBe
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hSg hSd) hBe
  have hW : 0 ≤ W := mul_nonneg hSu hBed
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (by norm_num) hSm)
      (add_nonneg
        (mul_nonneg (mul_nonneg hSg (add_nonneg hBd hSd)) hBe)
        (mul_nonneg hSu hBed))
  change Ap ^ 2 = X at hApSq
  have hApLe : Ap ≤ (1 + X) / 2 := by
    rw [← hApSq]
    nlinarith only [sq_nonneg (Ap - 1)]
  have hfac1 : Ap * (2 + Ap) ≤ 2 * (1 + X) := by
    rw [show Ap * (2 + Ap) = 2 * Ap + X by rw [← hApSq]; ring]
    linarith only [hApLe]
  have hfac2 : 1 + Ap ≤ 2 * (1 + X) := by
    linarith only [hApLe, hX]
  have hfac3 : (1 + Ap) * Ap ≤ 2 * (1 + X) := by
    rw [show (1 + Ap) * Ap = Ap + X by rw [← hApSq]; ring]
    linarith only [hApLe, hX]
  have hweighted :
      L * (Ap * (2 + Ap)) + Q * (1 + Ap) + W * ((1 + Ap) * Ap) ≤
        2 * (L + Q + W) * (1 + X) := by
    calc
      _ ≤ L * (2 * (1 + X)) + Q * (2 * (1 + X)) + W * (2 * (1 + X)) :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left hfac1 hL)
            (mul_le_mul_of_nonneg_left hfac2 hQ))
          (mul_le_mul_of_nonneg_left hfac3 hW)
      _ = 2 * (L + Q + W) * (1 + X) := by ring
  have hlo : K * D3 ≤ K * (1 + A) * (D3 + D2) := by
    have hs : D3 ≤ (1 + A) * (D3 + D2) := by
      calc
        D3 ≤ D3 + D2 := le_add_of_nonneg_right hD2
        _ ≤ (1 + A) * (D3 + D2) := by
          calc
            D3 + D2 = 1 * (D3 + D2) := (one_mul _).symm
            _ ≤ (1 + A) * (D3 + D2) :=
              mul_le_mul_of_nonneg_right
                (le_add_of_nonneg_right hA) (add_nonneg hD3 hD2)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hK
  calc
    2 * (Sm * (Sg * Bd * Ap * (2 + Ap) * D3 +
          Sg * Sd * (1 + Ap) * D3) * Be +
        Sm * (Su * (1 + Ap) * Ap) * Bed * D3) =
        2 * Sm *
          (L * (Ap * (2 + Ap)) + Q * (1 + Ap) + W * ((1 + Ap) * Ap)) * D3 := by
      dsimp only [L, Q, W]
      ring
    _ ≤ 2 * Sm * (2 * (L + Q + W) * (1 + X)) * D3 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hweighted (mul_nonneg (by norm_num) hSm)) hD3
    _ = K * D3 + (K * Cj * R) * A4 * D3 := by
      dsimp only [K, L, Q, W, X]
      ring
    _ ≤ K * (1 + A) * (D3 + D2) + (K * Cj * R) * A4 * D3 :=
      add_le_add hlo le_rfl

private theorem exists_ricciConnectionDerivativeTerm_fourthOrder_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R A A4 D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U) ≤
        (B0 R * (1 + A) * (D3 + D2) +
          B1 R * A4 * D3) ^ 2 := by
  obtain ⟨Kd, hKd, hdagB⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_two_radiusFree_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bd, hBd, hdagD⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Be, hBe, hslotB⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_metricComparisonEndomorphism_slot_one_covariantJetNormSq_two_bound (I := I) (M := M) g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bed, hBed, hslotD⟩ :=
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.exists_slotInsertEndoCc_metricComparisonEndomorphismField_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Cg, hCg, happG⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  obtain ⟨Kr, hKr, hdecomposition⟩ :=
    Analysis.Parabolic.RicciLinearization.ResidualCoefficient.exists_decompositionKernelContractionMonomialField_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happA⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  obtain ⟨Cj, hCj, hinterp⟩ :=
    covariantJetNormSq_three_interpolation (I := I) (M := M) g 2
  let Sd : ℝ := Real.sqrt Kd
  let Sg : ℝ := Real.sqrt (2 * Cg)
  let Su : ℝ := Real.sqrt (Cg * Kd)
  let Sm : ℝ := Real.sqrt (2 * Ca * Kr)
  have hSd : 0 ≤ Sd := Real.sqrt_nonneg _
  have hSg : 0 ≤ Sg := Real.sqrt_nonneg _
  have hSu : 0 ≤ Su := Real.sqrt_nonneg _
  have hSm : 0 ≤ Sm := Real.sqrt_nonneg _
  have hSdSq : Sd ^ 2 = Kd := by
    simpa only [Sd] using Real.sq_sqrt hKd
  have hSgSq : Sg ^ 2 = 2 * Cg := by
    simpa only [Sg] using Real.sq_sqrt (mul_nonneg (by norm_num) hCg)
  have hSuSq : Su ^ 2 = Cg * Kd := by
    simpa only [Su] using Real.sq_sqrt (mul_nonneg hCg hKd)
  have hSmSq : Sm ^ 2 = 2 * Ca * Kr := by
    simpa only [Sm] using
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hCa) hKr)
  let K : ℝ → ℝ := fun R =>
    4 * Sm *
      (Sg * (Bd R + Sd) * Be R + Su * Bed R)
  let B0 : ℝ → ℝ := K
  let B1 : ℝ → ℝ := fun R => K R * Cj * R
  have hK : ∀ R : ℝ, 0 ≤ R → 0 ≤ K R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg (by norm_num) hSm)
      (add_nonneg
        (mul_nonneg
          (mul_nonneg hSg (add_nonneg (hBd R hR) hSd))
          (hBe R hR))
        (mul_nonneg hSu (hBed R hR)))
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R hR
    exact hK R hR
  · intro R hR
    exact mul_nonneg
      (mul_nonneg (hK R hR) hCj) hR
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU
    R A A4 D2 D3 hR hA hA4 hD2 hD3
    hT2 hU2 hT4 hU4 hTU3
  let X : ℝ := Cj * (R * A4)
  let Ap : ℝ := Real.sqrt X
  have hX : 0 ≤ X :=
    mul_nonneg hCj (mul_nonneg hR hA4)
  have hAp : 0 ≤ Ap := Real.sqrt_nonneg _
  have hApSq : Ap ^ 2 = X := by
    simpa only [Ap] using Real.sq_sqrt hX
  have hT3i :
      covariantJetNormSq (I := I) (M := M) g 3 T ≤ Ap ^ 2 := by
    rw [hApSq]
    exact hinterp T R A4 hR hA4 hT2 hT4
  have hU3i :
      covariantJetNormSq (I := I) (M := M) g 3 U ≤ Ap ^ 2 := by
    rw [hApSq]
    exact hinterp U R A4 hR hA4 hU2 hU4
  have hTU2 :
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D3 ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) (T - U)).trans hTU3
  have hdagU0 :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        Kd * (1 + Ap ^ 2) :=
    hdagB gU U hU hUtie hδ_le hδ0 hδU
      |>.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hU3i) hKd)
  have hdagU :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        (Sd * (1 + Ap)) ^ 2 := by
    refine hdagU0.trans ?_
    rw [mul_pow, hSdSq]
    apply mul_le_mul_of_nonneg_left _ hKd
    calc
      1 + Ap ^ 2 ≤ 1 + Ap ^ 2 + 2 * Ap :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) hAp)
      _ = (1 + Ap) ^ 2 := by ring
  have hdagD0 :=
    hdagD gT gU T U hT hU hTtie hUtie
      hδ_le hδ0 hδT hδ_le hδ0 hδU
      R Ap D3 D3 hR hAp hD3 hD3
      hT2 hU2 hT3i hU3i hTU2 hTU3
  have hdagDiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        (Bd R * (2 + Ap) * D3) ^ 2 := by
    simpa only [
      show D3 + D3 + Ap * D3 = (2 + Ap) * D3 by ring,
      mul_assoc] using hdagD0
  have hgradT :
      covariantJetNormSq (I := I) (M := M) g 2
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T) ≤ Ap ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g T).trans hT3i
  have hgradU :
      covariantJetNormSq (I := I) (M := M) g 2
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 U) ≤ Ap ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g U).trans hU3i
  have hgradDiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U)) ≤ D3 ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g (T - U)).trans hTU3
  let GT : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT)
      (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T)
  let GU : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
      (CovariantGradient.covGrad (I := I) (M := M) g 0 2 U)
  let x : ℝ := Sg * Bd R * Ap * (2 + Ap) * D3
  let y : ℝ := Sg * Sd * (1 + Ap) * D3
  let z : ℝ := Su * (1 + Ap) * Ap
  have hx0 : 0 ≤ x :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg hSg (hBd R hR)) hAp)
          (add_nonneg (by norm_num) hAp))
      hD3
  have hy0 : 0 ≤ y :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg hSg hSd)
        (add_nonneg zero_le_one hAp))
      hD3
  have hz0 : 0 ≤ z :=
    mul_nonneg (mul_nonneg hSu (add_nonneg zero_le_one hAp)) hAp
  have hGcomb :
      ccOperatorFieldComp (I := I) (M := M) g 0 3 4
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T) +
        ccOperatorFieldComp (I := I) (M := M) g 0 3 4
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U)) =
        GT - GU := by
    simp only [GT, GU]
    rw [operatorFieldComposition_sub_left, covGrad_sub, DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right]
    exact sub_add_sub_cancel _ _ _
  have hGterm1 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
            (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T)) ≤
        Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2 := by
    refine (happG _ _).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hdagDiff hCg) hgradT
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
        (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T))
      (mul_nonneg hCg (sq_nonneg _))
  have hGterm2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
            (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U))) ≤
        Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2 := by
    refine (happG _ _).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hdagU hCg) hgradDiff
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
        (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U)))
      (mul_nonneg hCg (sq_nonneg _))
  have hxSq :
      2 * (Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2) = x ^ 2 := by
    simp only [x, mul_pow, hSgSq]
    ring
  have hySq :
      2 * (Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2) = y ^ 2 := by
    simp only [y, mul_pow, hSgSq, hSdSq]
    ac_rfl
  have hGdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (GT - GU) ≤ (x + y) ^ 2 := by
    rw [← hGcomb]
    refine (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
                (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
                  DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T)) +
            covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
                (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U)))) ≤
          2 * (Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2 +
            Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hGterm1 hGterm2) (by norm_num)
      _ = x ^ 2 + y ^ 2 := by rw [mul_add, hxSq, hySq]
      _ ≤ (x + y) ^ 2 := sq_add_sq_le_sq_add_of_nonneg hx0 hy0
  have hGU :
      covariantJetNormSq (I := I) (M := M) g 2 GU ≤ z ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 GU ≤
          Cg * covariantJetNormSq (I := I) (M := M) g 2
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) *
            covariantJetNormSq (I := I) (M := M) g 2
              (CovariantGradient.covGrad (I := I) (M := M) g 0 2 U) := by
        simpa only [GU] using happG
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 U)
      _ ≤ Cg * (Sd * (1 + Ap)) ^ 2 * Ap ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hdagU hCg) hgradU
          (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
            (CovariantGradient.covGrad (I := I) (M := M) g 0 2 U))
          (mul_nonneg hCg (sq_nonneg _))
      _ = z ^ 2 := by
        simp only [z, mul_pow, hSdSq, hSuSq]
        ac_rfl
  let ET : SmoothCcTensor g 2 2 :=
    Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gT)
  let EU : SmoothCcTensor g 2 2 :=
    Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gU)
  have hET :
      covariantJetNormSq (I := I) (M := M) g 2 ET ≤ (Be R) ^ 2 := by
    simpa only [ET] using
      hslotB gT T hT hTtie hδ_le hδ0 hδT R hR hT2
  have hEdiff :
      covariantJetNormSq (I := I) (M := M) g 2 (ET - EU) ≤
        (Bed R * D3) ^ 2 := by
    simpa only [ET, EU] using
      hslotD gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R D3 hR hD3 hT2 hU2 hTU2
  let u : ℝ := Sm * (x + y) * Be R
  let v : ℝ := Sm * z * Bed R * D3
  have hu0 : 0 ≤ u :=
    mul_nonneg (mul_nonneg hSm (add_nonneg hx0 hy0)) (hBe R hR)
  have hv0 : 0 ≤ v :=
    mul_nonneg
      (mul_nonneg (mul_nonneg hSm hz0) (hBed R hR)) hD3
  have hmono : ∀ σ : Equiv.Perm (Fin 4),
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ) ≤
        (u + v) ^ 2 := by
    intro σ
    have hfT :
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GT σ) ET := by
      rfl
    have hfU :
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GU σ) EU := by
      rfl
    have hsplit :
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                (I := I) (M := M) g g (GT - GU) σ) ET +
            ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                (I := I) (M := M) g g GU σ) (ET - EU) := by
      rw [hfT, hfU, DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField_sub]
      rw [operatorFieldComposition_sub_left, DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right]
      exact (sub_add_sub_cancel _ _ _).symm
    have hrDiff :
        covariantJetNormSq (I := I) (M := M) g 2
            (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
              (I := I) (M := M) g g (GT - GU) σ) ≤
          Kr * (x + y) ^ 2 :=
      (hdecomposition (GT - GU) σ).trans
        (mul_le_mul_of_nonneg_left hGdiff hKr)
    have hrU :
        covariantJetNormSq (I := I) (M := M) g 2
            (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GU σ) ≤
          Kr * z ^ 2 :=
      (hdecomposition GU σ).trans
        (mul_le_mul_of_nonneg_left hGU hKr)
    have hterm1 :
        covariantJetNormSq (I := I) (M := M) g 2
            (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                (I := I) (M := M) g g (GT - GU) σ) ET) ≤
          Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2 := by
      refine (happA _ _).trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hrDiff hCa) hET
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g ET)
        (mul_nonneg hCa (mul_nonneg hKr (sq_nonneg _)))
    have hterm2 :
        covariantJetNormSq (I := I) (M := M) g 2
            (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                (I := I) (M := M) g g GU σ) (ET - EU)) ≤
          Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2 := by
      refine (happA _ _).trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hrU hCa) hEdiff
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (ET - EU))
        (mul_nonneg hCa (mul_nonneg hKr (sq_nonneg z)))
    have huSq :
        2 * (Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2) = u ^ 2 := by
      simp only [u, mul_pow, hSmSq]
      ac_rfl
    have hvSq :
        2 * (Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2) = v ^ 2 := by
      simp only [v, mul_pow, hSmSq]
      ring
    rw [hsplit]
    refine (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
                (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                  (I := I) (M := M) g g (GT - GU) σ) ET) +
            covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
                (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                  (I := I) (M := M) g g GU σ) (ET - EU))) ≤
          2 * (Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2 +
            Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num)
      _ = u ^ 2 + v ^ 2 := by rw [mul_add, huSq, hvSq]
      _ ≤ (u + v) ^ 2 := sq_add_sq_le_sq_add_of_nonneg hu0 hv0
  have hDAT :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T =
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
            Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by
    rfl
  have hDAU :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U =
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
            Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by
    rfl
  have hsplit :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U =
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
              Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
              Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation) -
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap) := by
    rw [hDAT, hDAU]
    exact sub_sub_sub_comm _ _ _ _
  have hDAraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U) ≤
        (2 * (u + v)) ^ 2 := by
    rw [hsplit]
    refine (Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 _ _).trans ?_
    have hpa := hmono Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation
    have hpb := hmono DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
                  Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation -
                DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
                  Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation) +
            covariantJetNormSq (I := I) (M := M) g 2
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
                  DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap -
                DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
                  DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap)) ≤
          2 * ((u + v) ^ 2 + (u + v) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hpa hpb) (by norm_num)
      _ = (2 * (u + v)) ^ 2 := by ring
  let Z : ℝ :=
    B0 R * (1 + A) * (D3 + D2) + B1 R * A4 * D3
  have hscale : 2 * (u + v) ≤ Z :=
    ricciConnectionDerivativeTerm_fourthOrder_scalar_bound
      Sm Sg Sd Su (Bd R) (Be R) (Bed R) Cj R A A4 D2 D3 Ap
      hSm hSg hSd hSu (hBd R hR) (hBe R hR) (hBed R hR)
      hCj hR hA hA4 hD2 hD3 hApSq
  exact hDAraw.trans
    (pow_le_pow_left₀
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg hu0 hv0))
      hscale 2)

theorem exists_symmetricRicciTerm_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 (T - U) ≤ D4 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) (s • T) -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) (s • U)) ≤
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 :=
by
  obtain ⟨Ks, hKs, hsymm⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_ccInputSlotSymm_covariantJetNormSq_two_le (I := I) (M := M) hDim g
  obtain ⟨ρA, BA0, BA1, hρA, hBA0, hBA1, haa⟩ :=
    exists_ricciQuadraticConnectionTerm_fourthOrder_tame_difference_bound (I := I) (M := M) hDim g
  obtain ⟨BD0, BD1, hBD0, hBD1, hda⟩ :=
    exists_ricciConnectionDerivativeTerm_fourthOrder_tame_difference_bound (I := I) (M := M) hDim g
  let Cs : ℝ := Real.sqrt (2 * Ks)
  have hCs : 0 ≤ Cs := Real.sqrt_nonneg _
  have hCsSq : Cs ^ 2 = 2 * Ks := by
    simpa only [Cs] using
      Real.sq_sqrt (mul_nonneg (by norm_num) hKs)
  let B0 : ℝ → ℝ := fun R => Cs * (BA0 R + BD0 R)
  let B1 : ℝ → ℝ := fun R => Cs * (BA1 R + BD1 R)
  refine ⟨ρA, B0, B1, hρA, ?_, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg hCs
      (add_nonneg (hBA0 R hR) (hBD0 R hR))
  · intro R hR
    exact mul_nonneg hCs
      (add_nonneg (hBA1 R hR) (hBD1 R hR))
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN
    hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4 hTn hUn hTUn
    s hs
  have hδ_lt : δ < 1 :=
    lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ (1 : ℝ) := by
    nlinarith only [hs.1, hs.2]
  have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u := by
    intro x u v
    simp only [hcP, Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply] using hT x u v
  have hQsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g Q x u v =
        ccTensorBilin (I := I) g Q x v u := by
    intro x u v
    simp only [hcQ, Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply] using hU x u v
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [hgmT, hcP, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [hgmU, hcQ, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g U 0 hδU hδZ hs_mem x u v
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro x u v
    have hraw :=
      convexPerturbation_gFibreOpBound_abs
        (I := I) g T 0 hδT hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcP, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hδQ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g Q) δ := by
    intro x u v
    have hraw :=
      convexPerturbation_gFibreOpBound_abs
        (I := I) g U 0 hδU hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcQ, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 := by
    rw [hcP, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T) hs2).trans hT2
  have hQ2 : covariantJetNormSq (I := I) (M := M) g 2 Q ≤ R ^ 2 := by
    rw [hcQ, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g U) hs2).trans hU2
  have hP4 : covariantJetNormSq (I := I) (M := M) g 4 P ≤ A4 ^ 2 := by
    rw [hcP, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 4) g T) hs2).trans hT4
  have hQ4 : covariantJetNormSq (I := I) (M := M) g 4 Q ≤ A4 ^ 2 := by
    rw [hcQ, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 4) g U) hs2).trans hU4
  have hPQ3 : covariantJetNormSq (I := I) (M := M) g 3 (P - Q) ≤ D3 ^ 2 := by
    have hPQ : P - Q = s • (T - U) := by
      rw [hcP, hcQ, smul_sub]
    rw [hPQ, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g (T - U)) hs2).trans hTU3
  have hPn :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρA := by
    rw [hcP, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTn)
  have hQn :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρA := by
    rw [hcQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hUn)
  have hPQn :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have hPQ : P - Q = s • (T - U) := by
      rw [hcP, hcQ, smul_sub]
    rw [hPQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTUn)
  let SA : ℝ :=
    BA0 R * (1 + A) * (D3 + D2 + N) +
      BA1 R * A4 * (D3 + N)
  let SD : ℝ :=
    BD0 R * (1 + A) * (D3 + D2) +
      BD1 R * A4 * D3
  have hSA0 : 0 ≤ SA := by
    exact add_nonneg
      (mul_nonneg
        (mul_nonneg (hBA0 R hR) (by linarith))
        (by linarith))
      (mul_nonneg
        (mul_nonneg (hBA1 R hR) hA4)
        (add_nonneg hD3 hN))
  have hSD0 : 0 ≤ SD := by
    exact add_nonneg
      (mul_nonneg
        (mul_nonneg (hBD0 R hR) (by linarith))
        (add_nonneg hD3 hD2))
      (mul_nonneg
        (mul_nonneg (hBD1 R hR) hA4) hD3)
  have hAA :
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) ≤ SA ^ 2 := by
    simpa only [SA] using
      haa gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ hδZ
        R A A4 D2 D3 N hR hA hA4 hD2 hD3 hN
        hP2 hQ2 hP4 hQ4 hPQ3 hPn hQn hPQn
  have hDA :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q) ≤
        SD ^ 2 := by
    simpa only [SD] using
      hda gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ
        R A A4 D2 D3 hR hA hA4 hD2 hD3
        hP2 hQ2 hP4 hQ4 hPQ3
  have hlowT :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P =
        ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT +
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P := rfl
  have hlowU :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU +
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q := rfl
  have hlow :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q) := by
    rw [hlowT, hlowU]
    abel
  have hgood :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        ccInputSlotSymm (I := I) (M := M) g
          ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
              ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q)) := by
    change
      ccInputSlotSymm (I := I) (M := M) g
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P) -
          ccInputSlotSymm (I := I) (M := M) g
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q) =
        _
    rw [ccInputSlotSymm_sub, hlow]
  let W : ℝ :=
    (BA0 R + BD0 R) * (1 + A) * (D4 + D3 + D2 + N) +
      (BA1 R + BD1 R) * A4 * (D3 + N)
  have hLAA :
      (1 + A) * (D3 + D2 + N) ≤
        (1 + A) * (D4 + D3 + D2 + N) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hLDA :
      (1 + A) * (D3 + D2) ≤
        (1 + A) * (D4 + D3 + D2 + N) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hHDA :
      A4 * D3 ≤ A4 * (D3 + N) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN) hA4
  have hSAle :
      SA ≤
        BA0 R * ((1 + A) * (D4 + D3 + D2 + N)) +
          BA1 R * (A4 * (D3 + N)) := by
    simp only [SA]
    exact add_le_add
      (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hLAA (hBA0 R hR))
      (by
        ring_nf
        exact le_rfl)
  have hSDle :
      SD ≤
        BD0 R * ((1 + A) * (D4 + D3 + D2 + N)) +
          BD1 R * (A4 * (D3 + N)) := by
    simp only [SD]
    exact add_le_add
      (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hLDA (hBD0 R hR))
      (by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hHDA (hBD1 R hR))
  have hsum : SA + SD ≤ W := by
    calc
      SA + SD ≤
          (BA0 R * ((1 + A) * (D4 + D3 + D2 + N)) +
              BA1 R * (A4 * (D3 + N))) +
            (BD0 R * ((1 + A) * (D4 + D3 + D2 + N)) +
              BD1 R * (A4 * (D3 + N))) :=
        add_le_add hSAle hSDle
      _ = W := by
        simp only [W]
        ring
  have hW0 : 0 ≤ W := by
    exact add_nonneg
      (mul_nonneg
        (mul_nonneg
          (add_nonneg (hBA0 R hR) (hBD0 R hR))
          (by linarith))
        (by linarith))
      (mul_nonneg
        (mul_nonneg
          (add_nonneg (hBA1 R hR) (hBD1 R hR)) hA4)
        (add_nonneg hD3 hN))
  rw [show
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδT hδZ s) (s • T) -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g U 0 hδU hδZ s) (s • U) =
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q by
      rw [hgmT, hgmU, hcP, hcQ],
    hgood]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccInputSlotSymm (I := I) (M := M) g
          ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
              ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q))) ≤
      Ks * covariantJetNormSq (I := I) (M := M) g 2
        ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q)) :=
      hsymm _
    _ ≤ Ks * (2 * (SA ^ 2 + SD ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hKs
      refine (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add hAA hDA) (by norm_num)
    _ ≤ Ks * (2 * (SA + SD) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sq_add_sq_le_sq_add_of_nonneg hSA0 hSD0) (by norm_num)) hKs
    _ ≤ Ks * (2 * W ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg hSA0 hSD0) hsum 2) (by norm_num)) hKs
    _ = (Cs * W) ^ 2 := by
      conv_rhs => rw [mul_pow, hCsSq]
      ring
    _ =
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 := by
      simp only [B0, B1, W]
      apply congrArg (fun x : ℝ => x ^ 2)
      ring

private theorem exists_ricciQuadraticConnectionTerm_thirdOrder_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
      covariantJetNormSq (I := I) (M := M) g 2
          (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gU) ≤
        (B R * (1 + A) ^ 2 * (D3 + D2 + N)) ^ 2 := by
  obtain ⟨ρb, Fb, hρb, hFb, htraceB⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_ricciCometricFourTraceCoefficient_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρd, Fd, hρd, hFd, htraceD⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_ricciCometricFourTraceCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨Bk, hBk, hkerB⟩ :=
    exists_ricciQuadraticConnectionKernel_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Bd, hBd, hkerD⟩ :=
    exists_ricciQuadraticConnectionKernel_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 4 2
  let Cs : ℝ := Real.sqrt (2 * Ca)
  let B : ℝ → ℝ := fun R => Cs * (Fd * Bk R + Fb * Bd R)
  have hCs : 0 ≤ Cs := Real.sqrt_nonneg _
  have hCsSq : Cs ^ 2 = 2 * Ca := by
    simpa only [Cs] using Real.sq_sqrt (mul_nonneg (by norm_num) hCa)
  refine ⟨min ρb ρd, B, lt_min hρb hρd, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg hCs
      (add_nonneg
        (mul_nonneg hFd (hBk R hR))
        (mul_nonneg hFb (hBd R hR)))
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTn hUn hTUn
  have hTb := hTn.trans (min_le_left ρb ρd)
  have hUb := hUn.trans (min_le_left ρb ρd)
  have hTd := hTn.trans (min_le_right ρb ρd)
  have hUd := hUn.trans (min_le_right ρb ρd)
  let FT := TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g gT
  let FU := TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g gU
  let KT := ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gT
  let KU := ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gU
  have hFU : covariantJetNormSq (I := I) (M := M) g 2 FU ≤ Fb ^ 2 :=
    htraceB U gU hUtie hUb
  have hFTU : covariantJetNormSq (I := I) (M := M) g 2 (FT - FU) ≤
      (Fd * N) ^ 2 := by
    refine (htraceD T U gT gU hTtie hUtie hTd hUd).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hFd (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hTUn hFd) 2
  have hKT : covariantJetNormSq (I := I) (M := M) g 2 KT ≤
      (Bk R * (1 + A) ^ 2) ^ 2 :=
    hkerB gT T hT hTtie hδ_le hδ0 hδT hδZ
      R A hR hA hT2 hT3
  have hKTU : covariantJetNormSq (I := I) (M := M) g 2 (KT - KU) ≤
      (Bd R * (1 + A) * (D3 + D2 + A * D2)) ^ 2 :=
    hkerD gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU hδZ
      R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  have heq :
      ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gT -
          ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gU =
        ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT +
          ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU) := by
    simp only [ricciConnectionDifferenceQuadraticTerm, FT, FU, KT, KU, operatorFieldComposition_sub_left,
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right]
    module
  let Q : ℝ := 1 + A
  let S : ℝ := D3 + D2 + N
  let x : ℝ := Cs * Fd * Bk R * N * Q ^ 2
  let y : ℝ := Cs * Fb * Bd R * Q * (D3 + D2 + A * D2)
  have hQ : 0 ≤ Q := by simp only [Q]; exact add_nonneg zero_le_one hA
  have hS : 0 ≤ S := by simp only [S]; exact add_nonneg (add_nonneg hD3 hD2) hN
  have hx0 : 0 ≤ x := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg hCs hFd) (hBk R hR)) hN)
      (sq_nonneg Q)
  have hy0 : 0 ≤ y := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg hCs hFb) (hBd R hR)) hQ)
      (add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2))
  have hterm1 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT) ≤
        Ca * (Fd * N) ^ 2 * (Bk R * Q ^ 2) ^ 2 := by
    refine (happ (FT - FU) KT).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hFTU hCa) (by simpa only [Q] using hKT)
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g KT)
      (mul_nonneg hCa (sq_nonneg _))
  have hterm2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU)) ≤
        Ca * Fb ^ 2 *
          (Bd R * Q * (D3 + D2 + A * D2)) ^ 2 := by
    refine (happ FU (KT - KU)).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hFU hCa) (by simpa only [Q] using hKTU)
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (KT - KU))
      (mul_nonneg hCa (sq_nonneg Fb))
  rw [heq]
  have hsum :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 2 4 2 (FT - FU) KT +
            ccOperatorFieldComp (I := I) (M := M) g 2 4 2 FU (KT - KU)) ≤
        x ^ 2 + y ^ 2 := by
    refine (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    have hx : 2 * (Ca * (Fd * N) ^ 2 * (Bk R * Q ^ 2) ^ 2) =
        x ^ 2 := by
      simp only [x, mul_pow, hCsSq]
      ring
    have hy : 2 * (Ca * Fb ^ 2 *
        (Bd R * Q * (D3 + D2 + A * D2)) ^ 2) = y ^ 2 := by
      simp only [y, mul_pow, hCsSq]
      ring
    rw [← hx, ← hy]
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hterm1 (by norm_num))
      (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
  refine hsum.trans ((sq_add_sq_le_sq_add_of_nonneg hx0 hy0).trans ?_)
  have hNle : N ≤ S := by
    simp only [S]
    calc
      N ≤ D2 + N := le_add_of_nonneg_left hD2
      _ ≤ D3 + (D2 + N) := le_add_of_nonneg_left hD3
      _ = D3 + D2 + N := by ring
  have hinner : D3 + D2 + A * D2 ≤ Q * S := by
    simp only [Q, S]
    calc
      D3 + D2 + A * D2 ≤ D3 + D2 + A * D2 +
          (N + A * D3 + A * N) :=
        le_add_of_nonneg_right
          (add_nonneg (add_nonneg hN (mul_nonneg hA hD3)) (mul_nonneg hA hN))
      _ = (1 + A) * (D3 + D2 + N) := by ring
  have hxle : x ≤ Cs * Fd * Bk R * Q ^ 2 * S := by
    calc
      x = (Cs * Fd * Bk R * Q ^ 2) * N := by
        simp only [x]
        ring
      _ ≤ (Cs * Fd * Bk R * Q ^ 2) * S :=
        mul_le_mul_of_nonneg_left hNle
          (mul_nonneg
            (mul_nonneg (mul_nonneg hCs hFd) (hBk R hR)) (sq_nonneg Q))
      _ = Cs * Fd * Bk R * Q ^ 2 * S := by ring
  have hyle : y ≤ Cs * Fb * Bd R * Q ^ 2 * S := by
    calc
      y ≤ (Cs * Fb * Bd R * Q) * (Q * S) :=
        mul_le_mul_of_nonneg_left hinner
          (mul_nonneg
            (mul_nonneg (mul_nonneg hCs hFb) (hBd R hR)) hQ)
      _ = Cs * Fb * Bd R * Q ^ 2 * S := by ring
  have hxy : x + y ≤ B R * Q ^ 2 * S := by
    calc
      x + y ≤ Cs * Fd * Bk R * Q ^ 2 * S +
          Cs * Fb * Bd R * Q ^ 2 * S := add_le_add hxle hyle
      _ = B R * Q ^ 2 * S := by
        simp only [B]
        ring
  simpa only [Q, S] using
    pow_le_pow_left₀ (add_nonneg hx0 hy0) hxy 2

private theorem exists_ricciConnectionDerivativeTerm_thirdOrder_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R A D3 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U) ≤
        (B R * (1 + A ^ 2) * D3) ^ 2 := by
  obtain ⟨Kd, hKd, hdagB⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_two_radiusFree_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bd, hBd, hdagD⟩ :=
    exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Be, hBe, hslotB⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_metricComparisonEndomorphism_slot_one_covariantJetNormSq_two_bound (I := I) (M := M) g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Bed, hBed, hslotD⟩ :=
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.exists_slotInsertEndoCc_metricComparisonEndomorphismField_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Cg, hCg, happG⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  obtain ⟨Kr, hKr, hdecomposition⟩ :=
    Analysis.Parabolic.RicciLinearization.ResidualCoefficient.exists_decompositionKernelContractionMonomialField_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happA⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  let Sd : ℝ := Real.sqrt Kd
  let Sg : ℝ := Real.sqrt (2 * Cg)
  let Su : ℝ := Real.sqrt (Cg * Kd)
  let Sm : ℝ := Real.sqrt (2 * Ca * Kr)
  have hSd : 0 ≤ Sd := Real.sqrt_nonneg _
  have hSg : 0 ≤ Sg := Real.sqrt_nonneg _
  have hSu : 0 ≤ Su := Real.sqrt_nonneg _
  have hSm : 0 ≤ Sm := Real.sqrt_nonneg _
  have hSdSq : Sd ^ 2 = Kd := by
    simpa only [Sd] using Real.sq_sqrt hKd
  have hSgSq : Sg ^ 2 = 2 * Cg := by
    simpa only [Sg] using Real.sq_sqrt (mul_nonneg (by norm_num) hCg)
  have hSuSq : Su ^ 2 = Cg * Kd := by
    simpa only [Su] using Real.sq_sqrt (mul_nonneg hCg hKd)
  have hSmSq : Sm ^ 2 = 2 * Ca * Kr := by
    simpa only [Sm] using
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hCa) hKr)
  let B : ℝ → ℝ := fun R =>
    4 * Sm * (Sg * (Bd R + Sd) * Be R + Su * Bed R)
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := by
    intro R hR
    exact mul_nonneg
      (mul_nonneg (by norm_num) hSm)
      (add_nonneg
        (mul_nonneg
          (mul_nonneg hSg (add_nonneg (hBd R hR) hSd))
          (hBe R hR))
        (mul_nonneg hSu (hBed R hR)))
  refine ⟨B, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU R A D3 hR hA hD3
    hT2 hU2 hT3 hU3 hTU3
  let X : ℝ := A ^ 2
  let Ap : ℝ := A
  have hAp : 0 ≤ Ap := by simpa only [Ap] using hA
  have hApSq : Ap ^ 2 = X := by simp only [Ap, X]
  have hX : 0 ≤ X := by simp only [X]; exact sq_nonneg A
  have hT3i : covariantJetNormSq (I := I) (M := M) g 3 T ≤ Ap ^ 2 := by
    simpa only [Ap] using hT3
  have hU3i : covariantJetNormSq (I := I) (M := M) g 3 U ≤ Ap ^ 2 := by
    simpa only [Ap] using hU3
  have hTU2 : covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D3 ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) (T - U)).trans hTU3
  have hdagU0 :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        Kd * (1 + Ap ^ 2) :=
    hdagB gU U hU hUtie hδ_le hδ0 hδU
      |>.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hU3i) hKd)
  have hdagU :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        (Sd * (1 + Ap)) ^ 2 := by
    refine hdagU0.trans ?_
    rw [mul_pow, hSdSq]
    apply mul_le_mul_of_nonneg_left _ hKd
    calc
      1 + Ap ^ 2 ≤ 1 + Ap ^ 2 + 2 * Ap :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) hAp)
      _ = (1 + Ap) ^ 2 := by ring
  have hdagD0 :=
    hdagD gT gU T U hT hU hTtie hUtie
      hδ_le hδ0 hδT hδ_le hδ0 hδU
      R Ap D3 D3 hR hAp hD3 hD3
      hT2 hU2 hT3i hU3i hTU2 hTU3
  have hdagDiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        (Bd R * (2 + Ap) * D3) ^ 2 := by
    simpa only [
      show D3 + D3 + Ap * D3 = (2 + Ap) * D3 by ring,
      mul_assoc] using hdagD0
  have hgradT :
      covariantJetNormSq (I := I) (M := M) g 2
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T) ≤ Ap ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g T).trans hT3i
  have hgradU :
      covariantJetNormSq (I := I) (M := M) g 2
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 U) ≤ Ap ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g U).trans hU3i
  have hgradDiff :
      covariantJetNormSq (I := I) (M := M) g 2
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U)) ≤ D3 ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g (T - U)).trans hTU3
  let GT : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT)
      (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T)
  let GU : SmoothCcTensor g 0 4 :=
    ccOperatorFieldComp (I := I) (M := M) g 0 3 4
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
      (CovariantGradient.covGrad (I := I) (M := M) g 0 2 U)
  let x : ℝ := Sg * Bd R * Ap * (2 + Ap) * D3
  let y : ℝ := Sg * Sd * (1 + Ap) * D3
  let z : ℝ := Su * (1 + Ap) * Ap
  have hx0 : 0 ≤ x :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg hSg (hBd R hR)) hAp)
          (add_nonneg (by norm_num) hAp))
      hD3
  have hy0 : 0 ≤ y :=
    mul_nonneg (mul_nonneg (mul_nonneg hSg hSd) (add_nonneg zero_le_one hAp)) hD3
  have hz0 : 0 ≤ z :=
    mul_nonneg (mul_nonneg hSu (add_nonneg zero_le_one hAp)) hAp
  have hGcomb :
      ccOperatorFieldComp (I := I) (M := M) g 0 3 4
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T) +
        ccOperatorFieldComp (I := I) (M := M) g 0 3 4
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U)) =
        GT - GU := by
    simp only [GT, GU]
    rw [operatorFieldComposition_sub_left, covGrad_sub, DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right]
    module
  have hGterm1 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
            (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T)) ≤
        Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2 := by
    refine (happG _ _).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hdagDiff hCg) hgradT
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
        (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T))
      (mul_nonneg hCg (sq_nonneg _))
  have hGterm2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
            (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U))) ≤
        Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2 := by
    refine (happG _ _).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hdagU hCg) hgradDiff
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
        (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U)))
      (mul_nonneg hCg (sq_nonneg _))
  have hxSq :
      2 * (Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2) = x ^ 2 := by
    simp only [x, mul_pow, hSgSq]
    ring
  have hySq :
      2 * (Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2) = y ^ 2 := by
    simp only [y, mul_pow, hSgSq, hSdSq]
    ring
  have hGdiff : covariantJetNormSq (I := I) (M := M) g 2 (GT - GU) ≤
      (x + y) ^ 2 := by
    rw [← hGcomb]
    refine (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
                (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
                  DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 T)) +
            covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 0 3 4
                (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
                (CovariantGradient.covGrad (I := I) (M := M) g 0 2 (T - U)))) ≤
          2 * (Cg * (Bd R * (2 + Ap) * D3) ^ 2 * Ap ^ 2 +
            Cg * (Sd * (1 + Ap)) ^ 2 * D3 ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hGterm1 hGterm2) (by norm_num)
      _ = x ^ 2 + y ^ 2 := by rw [← hxSq, ← hySq]; ring
      _ ≤ (x + y) ^ 2 := sq_add_sq_le_sq_add_of_nonneg hx0 hy0
  have hGU : covariantJetNormSq (I := I) (M := M) g 2 GU ≤ z ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 GU ≤
          Cg * covariantJetNormSq (I := I) (M := M) g 2
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) *
            covariantJetNormSq (I := I) (M := M) g 2
              (CovariantGradient.covGrad (I := I) (M := M) g 0 2 U) := by
        simpa only [GU] using happG
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU)
          (CovariantGradient.covGrad (I := I) (M := M) g 0 2 U)
      _ ≤ Cg * (Sd * (1 + Ap)) ^ 2 * Ap ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hdagU hCg) hgradU
          (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
            (CovariantGradient.covGrad (I := I) (M := M) g 0 2 U))
          (mul_nonneg hCg (sq_nonneg _))
      _ = z ^ 2 := by
        simp only [z, mul_pow, hSdSq, hSuSq]
        ring
  let ET : SmoothCcTensor g 2 2 :=
    Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gT)
  let EU : SmoothCcTensor g 2 2 :=
    Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gU)
  have hET : covariantJetNormSq (I := I) (M := M) g 2 ET ≤ (Be R) ^ 2 := by
    simpa only [ET] using
      hslotB gT T hT hTtie hδ_le hδ0 hδT R hR hT2
  have hEdiff : covariantJetNormSq (I := I) (M := M) g 2 (ET - EU) ≤
      (Bed R * D3) ^ 2 := by
    simpa only [ET, EU] using
      hslotD gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R D3 hR hD3 hT2 hU2 hTU2
  let u : ℝ := Sm * (x + y) * Be R
  let v : ℝ := Sm * z * Bed R * D3
  have hu0 : 0 ≤ u :=
    mul_nonneg (mul_nonneg hSm (add_nonneg hx0 hy0)) (hBe R hR)
  have hv0 : 0 ≤ v :=
    mul_nonneg (mul_nonneg (mul_nonneg hSm hz0) (hBed R hR)) hD3
  have hmono : ∀ σ : Equiv.Perm (Fin 4),
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ) ≤
        (u + v) ^ 2 := by
    intro σ
    have hfT :
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GT σ) ET := by rfl
    have hfU :
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GU σ) EU := by rfl
    have hsplit :
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT σ -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU σ =
          ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                (I := I) (M := M) g g (GT - GU) σ) ET +
            ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                (I := I) (M := M) g g GU σ) (ET - EU) := by
      rw [hfT, hfU, DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField_sub]
      exact operatorFieldComposition_sub (I := I) (M := M) g 2 2 2 _ _ _ _
    have hrDiff :
        covariantJetNormSq (I := I) (M := M) g 2
            (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
              (I := I) (M := M) g g (GT - GU) σ) ≤
          Kr * (x + y) ^ 2 :=
      (hdecomposition (GT - GU) σ).trans
        (mul_le_mul_of_nonneg_left hGdiff hKr)
    have hrU :
        covariantJetNormSq (I := I) (M := M) g 2
            (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
              (I := I) (M := M) g g GU σ) ≤ Kr * z ^ 2 :=
      (hdecomposition GU σ).trans (mul_le_mul_of_nonneg_left hGU hKr)
    have hterm1 :
        covariantJetNormSq (I := I) (M := M) g 2
            (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                (I := I) (M := M) g g (GT - GU) σ) ET) ≤
          Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2 := by
      refine (happA _ _).trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hrDiff hCa) hET
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g ET)
        (mul_nonneg hCa (mul_nonneg hKr (sq_nonneg _)))
    have hterm2 :
        covariantJetNormSq (I := I) (M := M) g 2
            (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
              (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                (I := I) (M := M) g g GU σ) (ET - EU)) ≤
          Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2 := by
      refine (happA _ _).trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hrU hCa) hEdiff
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (ET - EU))
        (mul_nonneg hCa (mul_nonneg hKr (sq_nonneg z)))
    have huSq :
        2 * (Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2) = u ^ 2 := by
      simp only [u, mul_pow, hSmSq]
      ring
    have hvSq :
        2 * (Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2) = v ^ 2 := by
      simp only [v, mul_pow, hSmSq]
      ring
    rw [hsplit]
    refine (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
                (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                  (I := I) (M := M) g g (GT - GU) σ) ET) +
            covariantJetNormSq (I := I) (M := M) g 2
              (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
                (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.decompositionKernelContractionMonomialField
                  (I := I) (M := M) g g GU σ) (ET - EU))) ≤
          2 * (Ca * (Kr * (x + y) ^ 2) * (Be R) ^ 2 +
            Ca * (Kr * z ^ 2) * (Bed R * D3) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num)
      _ = u ^ 2 + v ^ 2 := by rw [← huSq, ← hvSq]; ring
      _ ≤ (u + v) ^ 2 := sq_add_sq_le_sq_add_of_nonneg hu0 hv0
  have hDAT :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T =
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
            Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by rfl
  have hDAU :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U =
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
            Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap := by rfl
  have hsplit :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U =
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
              Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
              Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation) -
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap) := by
    rw [hDAT, hDAU]
    abel
  have hDAraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gT T -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gU U) ≤
        (2 * (u + v)) ^ 2 := by
    rw [hsplit]
    refine (Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 _ _).trans ?_
    have hpa := hmono Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation
    have hpb := hmono DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
                  Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation -
                DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
                  Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation) +
            covariantJetNormSq (I := I) (M := M) g 2
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gT GT
                  DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap -
                DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeContractionMonomial (I := I) (M := M) g gU GU
                  DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeFirstPairSwap)) ≤
          2 * ((u + v) ^ 2 + (u + v) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hpa hpb) (by norm_num)
      _ = (2 * (u + v)) ^ 2 := by ring
  have hApLe : Ap ≤ (1 + X) / 2 := by
    rw [← hApSq]
    nlinarith only [sq_nonneg (Ap - 1)]
  have hfac1 : Ap * (2 + Ap) ≤ 2 * (1 + X) := by
    rw [show Ap * (2 + Ap) = 2 * Ap + X by rw [← hApSq]; ring]
    linarith only [hApLe]
  have hfac2 : 1 + Ap ≤ 2 * (1 + X) := by linarith only [hApLe, hX]
  have hfac3 : (1 + Ap) * Ap ≤ 2 * (1 + X) := by
    rw [show (1 + Ap) * Ap = Ap + X by rw [← hApSq]; ring]
    linarith only [hApLe, hX]
  have hxlin : x ≤ 2 * Sg * Bd R * (1 + X) * D3 := by
    calc
      x = Sg * Bd R * (Ap * (2 + Ap)) * D3 := by simp only [x]; ring
      _ ≤ Sg * Bd R * (2 * (1 + X)) * D3 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac1
            (mul_nonneg hSg (hBd R hR))) hD3
      _ = 2 * Sg * Bd R * (1 + X) * D3 := by ring
  have hylin : y ≤ 2 * Sg * Sd * (1 + X) * D3 := by
    calc
      y ≤ Sg * Sd * (2 * (1 + X)) * D3 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac2 (mul_nonneg hSg hSd)) hD3
      _ = 2 * Sg * Sd * (1 + X) * D3 := by ring
  have hzlin : z ≤ 2 * Su * (1 + X) := by
    calc
      z = Su * ((1 + Ap) * Ap) := by simp only [z]; ring
      _ ≤ Su * (2 * (1 + X)) := mul_le_mul_of_nonneg_left hfac3 hSu
      _ = 2 * Su * (1 + X) := by ring
  have hxy : x + y ≤
      2 * Sg * (Bd R + Sd) * (1 + X) * D3 := by
    calc
      x + y ≤ 2 * Sg * Bd R * (1 + X) * D3 +
          2 * Sg * Sd * (1 + X) * D3 := add_le_add hxlin hylin
      _ = 2 * Sg * (Bd R + Sd) * (1 + X) * D3 := by ring
  have huLin : u ≤
      2 * Sm * (Sg * (Bd R + Sd) * Be R) * (1 + X) * D3 := by
    calc
      u ≤ Sm * (2 * Sg * (Bd R + Sd) * (1 + X) * D3) * Be R :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxy hSm) (hBe R hR)
      _ = 2 * Sm * (Sg * (Bd R + Sd) * Be R) *
          (1 + X) * D3 := by ring
  have hvLin : v ≤
      2 * Sm * (Su * Bed R) * (1 + X) * D3 := by
    calc
      v ≤ Sm * (2 * Su * (1 + X)) * Bed R * D3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hzlin hSm) (hBed R hR)) hD3
      _ = 2 * Sm * (Su * Bed R) * (1 + X) * D3 := by ring
  have huv : u + v ≤
      2 * Sm * (Sg * (Bd R + Sd) * Be R + Su * Bed R) *
        (1 + X) * D3 := by
    calc
      u + v ≤
          2 * Sm * (Sg * (Bd R + Sd) * Be R) * (1 + X) * D3 +
            2 * Sm * (Su * Bed R) * (1 + X) * D3 :=
        add_le_add huLin hvLin
      _ = 2 * Sm * (Sg * (Bd R + Sd) * Be R + Su * Bed R) *
          (1 + X) * D3 := by ring
  have hscale : 2 * (u + v) ≤ B R * (1 + X) * D3 := by
    calc
      2 * (u + v) ≤
          2 * (2 * Sm *
            (Sg * (Bd R + Sd) * Be R + Su * Bed R) *
            (1 + X) * D3) :=
        mul_le_mul_of_nonneg_left huv (by norm_num)
      _ = B R * (1 + X) * D3 := by
        simp only [B]
        ring
  simpa only [X] using hDAraw.trans
    (pow_le_pow_left₀
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (add_nonneg hu0 hv0))
      hscale 2)

theorem exists_symmetricRicciTerm_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) (s • T) -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) (s • U)) ≤
        (B R * (1 + A ^ 2) * (D3 + D2 + N)) ^ 2 := by
  obtain ⟨Ks, hKs, hsymm⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_ccInputSlotSymm_covariantJetNormSq_two_le (I := I) (M := M) hDim g
  obtain ⟨ρA, BA, hρA, hBA, haa⟩ :=
    exists_ricciQuadraticConnectionTerm_thirdOrder_tame_difference_bound (I := I) (M := M) hDim g
  obtain ⟨BD, hBD, hda⟩ :=
    exists_ricciConnectionDerivativeTerm_thirdOrder_tame_difference_bound (I := I) (M := M) hDim g
  let Cs : ℝ := Real.sqrt (2 * Ks)
  let B : ℝ → ℝ := fun R => Cs * (2 * BA R + BD R)
  have hCs : 0 ≤ Cs := Real.sqrt_nonneg _
  have hCsSq : Cs ^ 2 = 2 * Ks := by
    simpa only [Cs] using
      Real.sq_sqrt (mul_nonneg (by norm_num) hKs)
  refine ⟨ρA, B, hρA, ?_, ?_⟩
  · intro R hR
    exact mul_nonneg hCs
      (add_nonneg (mul_nonneg (by norm_num) (hBA R hR)) (hBD R hR))
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A D2 D3 N hR hA hD2 hD3 hN
    hT2 hU2 hT3 hU3 hTU2 hTU3 hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s
  set P : SmoothCcTensor g 0 2 := s • T
  set Q : SmoothCcTensor g 0 2 := s • U
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ (1 : ℝ) := by
    simpa only [one_pow] using pow_le_pow_left₀ hs.1 hs.2 2
  have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u := by
    intro x u v
    simp only [P, Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply] using hT x u v
  have hQsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g Q x u v =
        ccTensorBilin (I := I) g Q x v u := by
    intro x u v
    simp only [Q, Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply] using hU x u v
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [gmT, P, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [gmU, Q, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem
        (I := I) g U 0 hδU hδZ hs_mem x u v
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro x u v
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g T 0 hδT hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),
        abs_of_nonneg hs.1]
      ring
    simpa only [P, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hδQ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g Q) δ := by
    intro x u v
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g U 0 hδU hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2),
        abs_of_nonneg hs.1]
      ring
    simpa only [Q, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 := by
    rw [show P = s • T by rfl, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T) hs2).trans hT2
  have hQ2 : covariantJetNormSq (I := I) (M := M) g 2 Q ≤ R ^ 2 := by
    rw [show Q = s • U by rfl, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g U) hs2).trans hU2
  have hP3 : covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 := by
    rw [show P = s • T by rfl, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T) hs2).trans hT3
  have hQ3 : covariantJetNormSq (I := I) (M := M) g 3 Q ≤ A ^ 2 := by
    rw [show Q = s • U by rfl, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g U) hs2).trans hU3
  have hPQ2 : covariantJetNormSq (I := I) (M := M) g 2 (P - Q) ≤ D2 ^ 2 := by
    have hPQ : P - Q = s • (T - U) := by
      simp only [P, Q, smul_sub]
    rw [hPQ, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (T - U)) hs2).trans hTU2
  have hPQ3 : covariantJetNormSq (I := I) (M := M) g 3 (P - Q) ≤ D3 ^ 2 := by
    have hPQ : P - Q = s • (T - U) := by
      simp only [P, Q, smul_sub]
    rw [hPQ, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g (T - U)) hs2).trans hTU3
  have hPn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρA := by
    rw [show P = s • T by rfl, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTn)
  have hQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρA := by
    rw [show Q = s • U by rfl, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hUn)
  have hPQn : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have hPQ : P - Q = s • (T - U) := by
      simp only [P, Q, smul_sub]
    rw [hPQ, ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTUn)
  let S : ℝ := D3 + D2 + N
  let SA : ℝ := BA R * (1 + A) ^ 2 * S
  let SD : ℝ := BD R * (1 + A ^ 2) * D3
  have hS : 0 ≤ S := by
    simp only [S]
    exact add_nonneg (add_nonneg hD3 hD2) hN
  have hSA0 : 0 ≤ SA :=
    mul_nonneg (mul_nonneg (hBA R hR) (sq_nonneg _)) hS
  have hSD0 : 0 ≤ SD :=
    mul_nonneg
      (mul_nonneg (hBD R hR) (add_nonneg (by norm_num) (sq_nonneg A))) hD3
  have hAA : covariantJetNormSq (I := I) (M := M) g 2
      (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
        ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) ≤ SA ^ 2 := by
    simpa only [SA, S] using
      haa gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ hδZ R A D2 D3 N
        hR hA hD2 hD3 hN hP2 hQ2 hP3 hQ3 hPQ2 hPQ3 hPn hQn hPQn
  have hDA : covariantJetNormSq (I := I) (M := M) g 2
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q) ≤ SD ^ 2 := by
    simpa only [SD] using
      hda gmT gmU P Q hPsymm hQsymm hPtie hQtie
        hδ_le hδ0 hδP hδQ R A D3 hR hA hD3
        hP2 hQ2 hP3 hQ3 hPQ3
  have hlowT :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P =
        ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT +
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P := rfl
  have hlowU :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU +
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q := rfl
  have hlow :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q) := by
    rw [hlowT, hlowU]
    abel
  have hgood :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q =
        ccInputSlotSymm (I := I) (M := M) g
          ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
              ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q)) := by
    change ccInputSlotSymm (I := I) (M := M) g
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmT P) -
        ccInputSlotSymm (I := I) (M := M) g
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gmU Q) = _
    rw [ccInputSlotSymm_sub, hlow]
  have hfac : (1 + A) ^ 2 ≤ 2 * (1 + A ^ 2) := by
    nlinarith only [sq_nonneg (A - 1)]
  have hD3S : D3 ≤ S := by
    simp only [S]
    calc
      D3 ≤ D3 + (D2 + N) := le_add_of_nonneg_right (add_nonneg hD2 hN)
      _ = D3 + D2 + N := by ring
  let W : ℝ := (2 * BA R + BD R) * (1 + A ^ 2) * S
  have hSAle : SA ≤ 2 * BA R * (1 + A ^ 2) * S := by
    simp only [SA]
    calc
      BA R * (1 + A) ^ 2 * S ≤ BA R * (2 * (1 + A ^ 2)) * S :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac (hBA R hR)) hS
      _ = 2 * BA R * (1 + A ^ 2) * S := by ring
  have hSDle : SD ≤ BD R * (1 + A ^ 2) * S := by
    simp only [SD]
    exact mul_le_mul_of_nonneg_left hD3S
      (mul_nonneg (hBD R hR) (add_nonneg (by norm_num) (sq_nonneg A)))
  have hsum : SA + SD ≤ W := by
    calc
      SA + SD ≤ 2 * BA R * (1 + A ^ 2) * S +
          BD R * (1 + A ^ 2) * S := add_le_add hSAle hSDle
      _ = W := by simp only [W]; ring
  have hW0 : 0 ≤ W := by
    exact mul_nonneg
      (mul_nonneg
        (add_nonneg (mul_nonneg (by norm_num) (hBA R hR)) (hBD R hR))
        (add_nonneg (by norm_num) (sq_nonneg A))) hS
  rw [hgood]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccInputSlotSymm (I := I) (M := M) g
          ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
              ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
              DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q))) ≤
      Ks * covariantJetNormSq (I := I) (M := M) g 2
        ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmT -
            ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gmU) +
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmT P -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gmU Q)) := hsymm _
    _ ≤ Ks * (2 * (SA ^ 2 + SD ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hKs
      exact (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans
        (mul_le_mul_of_nonneg_left (add_le_add hAA hDA) (by norm_num))
    _ ≤ Ks * (2 * (SA + SD) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sq_add_sq_le_sq_add_of_nonneg hSA0 hSD0) (by norm_num)) hKs
    _ ≤ Ks * (2 * W ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg hSA0 hSD0) hsum 2) (by norm_num)) hKs
    _ = (Cs * W) ^ 2 := by
      conv_rhs => rw [mul_pow, hCsSq]
      ring
    _ = (B R * (1 + A ^ 2) * (D3 + D2 + N)) ^ 2 := by
      simp only [B, W, S]
      apply congrArg (fun x : ℝ => x ^ 2)
      ring

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing

end
