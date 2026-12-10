module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.JetBounds
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.BackgroundDifference
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CovariantDerivativeTerm
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.EndomorphismTermBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.FirstOrderBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldCompositionSobolevBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.MixedConnectionExpansion

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.CovariantDerivative

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion.TopOrderSeparation

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.Decomposition

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.VectorBundle.Expansion

public import DifferentialGeometry.Analysis.Calculus.CovariantDerivative.OperatorApplication

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.Jets

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField
open DifferentialGeometry.Geometry.Operator.Tensor
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.RicciConnectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]



omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private theorem topNorm_le
    (g : SmoothRiemannianMetric I M) {P : SmoothCcTensor g 0 2} {A : ℝ}
    (hA : 0 ≤ A)
    (hP : (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ A ^ 2) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 P‖ ≤ A := by
  have hmem : 3 ∈ Finset.range 4 := by norm_num
  have hsingle : ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 P‖ ^ 2 ≤ A ^ 2 :=
    (Finset.single_le_sum
      (f := fun j : ℕ => ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2)
      (fun j _ => sq_nonneg _) hmem).trans hP
  nlinarith [norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 P)]

private theorem insertion_tame_square (s c b₀ b₁ b a : ℝ) :
    s ^ 2 * (c * (b₀ + b₁ * a) * b) ^ 2 =
      (s * (c * b₀ * b) + s * (c * b₁ * b) * a) ^ 2 := by
  ring

private noncomputable def bgKappa
    (g₀ g₁ gB : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 3 :=
  TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB -
    TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀

private noncomputable def bgAmixHalf
    (g₀ g₁ gB : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) : SmoothCcTensor g₀ 2 2 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
    (reindexedPureTrace (I := I) (M := M) g₀ g₁ 2 σ)
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4
      (reindexedPureTrace (I := I) (M := M) g₀ g₁ 4 Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3
          (bgKappa (I := I) (M := M) g₀ g₁ gB))
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 5 3
          (reindexedPureTrace (I := I) (M := M) g₀ g₁ 3 Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 2
            (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)))))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem lieCorrectionZeroKappa_eq_metricConnectionDifferenceLoweredCoefficient_local
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB =
      metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ gB := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem amixHalf_bg
    (g₀ g₁ gB : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) :
    lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB σ -
        lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ g₀ σ =
      bgAmixHalf (I := I) (M := M) g₀ g₁ gB σ := by
  unfold lieCorrectionZeroMixedConnectionHalfExpansion bgAmixHalf bgKappa
  rw [lieCorrectionZeroKappa_eq_metricConnectionDifferenceLoweredCoefficient_local,
    lieCorrectionZeroKappa_eq_metricConnectionDifferenceLoweredCoefficient_local,
    ← OperatorField.ccOperatorFieldComp_sub_right, ← OperatorField.ccOperatorFieldComp_sub_right,
    ← OperatorField.operatorFieldComposition_sub_left, ← Tensor.CovGrad.Permutation.slotExtendIter_sub]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem bgAmix_eq
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ gB -
        lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ g₀ =
      (2 : ℝ) •
        (bgAmixHalf (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
          bgAmixHalf (I := I) (M := M) g₀ g₁ gB
            (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) := by
  rw [lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g₀ g₁ gB,
    lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g₀ g₁ g₀]
  have h0 := amixHalf_bg (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  have h1 := amixHalf_bg (I := I) (M := M) g₀ g₁ gB
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  simp only [lieCorrectionZeroMixedConnectionExpansion]
  rw [show
      (2 : ℝ) •
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) -
        (2 : ℝ) •
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ g₀ lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ g₀
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) =
        (2 : ℝ) •
          ((lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
              lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ g₀ lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) +
            (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ gB
                (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
              lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g₀ g₁ g₀
                (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))) by module,
    h0, h1]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem lieCorrectionZeroPureDT_eq_pureTrace_local
    (g₀ g₁ : SmoothRiemannianMetric I M) (p : ℕ) :
    cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ p =
      pureTrace (I := I) (M := M) g₀ g₁ p := rfl

private theorem amixHalf_tame
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (σ : Equiv.Perm (Fin 4)) (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (bgAmixHalf (I := I) (M := M) g₀ g₁ gB σ)‖ ^ 2) ≤
          (B R * A) ^ 2 := by
  classical
  obtain ⟨Bt2, hBt2, htr2⟩ := trace_h2 (I := I) (M := M) 2 hDim g₀ hδ₀
  obtain ⟨Bt3, hBt3, htr3⟩ := trace_h2 (I := I) (M := M) 3 hDim g₀ hδ₀
  obtain ⟨Bt4, hBt4, htr4⟩ := trace_h2 (I := I) (M := M) 4 hDim g₀ hδ₀
  obtain ⟨BK, hBK, hkd⟩ := kappaDiff_h2 (I := I) (M := M) hDim g₀ gB
  obtain ⟨Cq, hCq, hqprod⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 2 5 3
  obtain ⟨Cn, hCn, hnprod⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 2 3 6
  obtain ⟨Cm, hCm, hmprod⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 2 6 4
  obtain ⟨Co, hCo, hoprod⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 2 4 2
  let sf : ℕ → ℝ := fun w => Real.sqrt ((Module.finrank ℝ E : ℝ) ^ w)
  let B : ℝ → ℝ := fun R =>
    Co * Bt2 R *
      (Cm * Bt4 R * (Cn * (sf 3 * BK R) * (Cq * Bt3 R * (sf 2 * 4))))
  have hsf : ∀ w : ℕ, 0 ≤ sf w := fun w => Real.sqrt_nonneg _
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCo (hBt2 R hR))
      (mul_nonneg (mul_nonneg hCm (hBt4 R hR))
        (mul_nonneg (mul_nonneg hCn (mul_nonneg (hsf 3) (hBK R hR)))
          (mul_nonneg (mul_nonneg hCq (hBt3 R hR))
            (mul_nonneg (hsf 2) (by norm_num)))))
  refine ⟨B, hB, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound σ R A hR hA hP2 hP
  let Qb : ℝ := Cq * Bt3 R * (sf 2 * (4 * A))
  let Nb : ℝ := Cn * (sf 3 * BK R) * Qb
  let Mb : ℝ := Cm * Bt4 R * Nb
  let Ob : ℝ := Co * Bt2 R * Mb
  have hQb : 0 ≤ Qb :=
    mul_nonneg (mul_nonneg hCq (hBt3 R hR))
      (mul_nonneg (hsf 2) (mul_nonneg (by norm_num) hA))
  have hNb : 0 ≤ Nb :=
    mul_nonneg (mul_nonneg hCn (mul_nonneg (hsf 3) (hBK R hR))) hQb
  have hMb : 0 ≤ Mb := mul_nonneg (mul_nonneg hCm (hBt4 R hR)) hNb
  let KD : SmoothCcTensor g₀ 0 3 :=
    bgKappa (I := I) (M := M) g₀ g₁ gB
  let K0 : SmoothCcTensor g₀ 0 3 :=
    TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀
  let KDs : SmoothCcTensor g₀ 3 6 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 KD
  let K0s : SmoothCcTensor g₀ 2 5 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 2 K0
  let T2 : SmoothCcTensor g₀ 4 2 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 2 σ
  let T3 : SmoothCcTensor g₀ 5 3 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 3 Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let T4 : SmoothCcTensor g₀ 6 4 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 4 Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let Qf : SmoothCcTensor g₀ 2 3 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 5 3 T3 K0s
  let Nf : SmoothCcTensor g₀ 2 6 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6 KDs Qf
  let Mid : SmoothCcTensor g₀ 2 4 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4 T4 Nf
  have hKD : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i KD‖ ^ 2) ≤ (BK R) ^ 2 := by
    have hraw := hkd g₁ P htie R hR hP2
    have hneg : KD =
        -(TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀ -
          TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB) := by
      simp only [KD, bgKappa]
      exact (neg_sub _ _).symm
    rw [hneg]
    simpa only [iteratedCovGrad_neg, norm_neg] using hraw
  have hK0 : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i K0‖ ^ 2) ≤ (4 * A) ^ 2 := by
    simpa only [K0] using kappaSelf_h2
      (I := I) (M := M) g₀ g₁ P htie A hP
  have hKDs : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 6 i KDs‖ ^ 2) ≤
        (sf 3 * BK R) ^ 2 := by
    simpa only [KDs, sf] using slotIter_h2b
      (I := I) (M := M) g₀ 0 3 3 KD (BK R) hKD
  have hK0s : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 5 i K0s‖ ^ 2) ≤
        (sf 2 * (4 * A)) ^ 2 := by
    simpa only [K0s, sf] using slotIter_h2b
      (I := I) (M := M) g₀ 0 3 2 K0 (4 * A) hK0
  have hT2 : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i T2‖ ^ 2) ≤ (Bt2 R) ^ 2 := by
    simpa only [T2, lieCorrectionZeroTr, reindexedPureTrace,
      lieCorrectionZeroPureDT_eq_pureTrace_local] using
      htr2 g₁ P htie hδ_le hδ_nonneg hbound
      σ R hR hP2
  have hT3 : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 5 3 i T3‖ ^ 2) ≤ (Bt3 R) ^ 2 := by
    simpa only [T3, lieCorrectionZeroTr, reindexedPureTrace,
      lieCorrectionZeroPureDT_eq_pureTrace_local] using
      htr3 g₁ P htie hδ_le hδ_nonneg hbound
      Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour R hR hP2
  have hT4 : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 i T4‖ ^ 2) ≤ (Bt4 R) ^ 2 := by
    simpa only [T4, lieCorrectionZeroTr, reindexedPureTrace,
      lieCorrectionZeroPureDT_eq_pureTrace_local] using
      htr4 g₁ P htie hδ_le hδ_nonneg hbound
      Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne R hR hP2
  have hQf : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i Qf‖ ^ 2) ≤ Qb ^ 2 := by
    simpa only [Qf, Qb] using hqprod T3 K0s (Bt3 R) (sf 2 * (4 * A))
      (hBt3 R hR) (mul_nonneg (hsf 2) (mul_nonneg (by norm_num) hA))
      hT3 hK0s
  have hNf : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i Nf‖ ^ 2) ≤ Nb ^ 2 := by
    simpa only [Nf, Nb] using hnprod KDs Qf (sf 3 * BK R) Qb
      (mul_nonneg (hsf 3) (hBK R hR)) hQb hKDs hQf
  have hMid : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 i Mid‖ ^ 2) ≤ Mb ^ 2 := by
    simpa only [Mid, Mb] using hmprod T4 Nf (Bt4 R) Nb
      (hBt4 R hR) hNb hT4 hNf
  have hform : bgAmixHalf (I := I) (M := M) g₀ g₁ gB σ =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2 Mid := rfl
  rw [hform]
  calc
    _ ≤ Ob ^ 2 := by
      simpa only [Ob] using hoprod T2 Mid (Bt2 R) Mb
        (hBt2 R hR) hMb hT2 hMid
    _ = (B R * A) ^ 2 := by
      simp only [Ob, Mb, Nb, Qb, B]
      ring

theorem exists_deTurckLieConnectionDifferenceDerivCoeffField_background_difference_jet_two_tame_bound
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
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ gB -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨C, hC, hpt⟩ := PalatiniDecomposition.palatiniCovDerivTermDiff_pointwise_gridWindow (I := I) (M := M) g₀ gB hδ₀
  obtain ⟨B0, B1, hB0, hB1, hgrid⟩ :=
    h2_grid_tame (I := I) (M := M) hDim g₀ C hC
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  apply hgrid P
    (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ gB -
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀)
    R A hR hA hP2 (topNorm_le (I := I) (M := M) g₀ hA hP3)
  intro i hi x
  simpa only [lowJetGrid, Sobolev.antidiagonalTupleGridWindow,
    Combinatorics.compositionGrid] using
      hpt g₁ P htie hδ_le hδ_nonneg hbound i x

theorem exists_deTurckLieCovariantDerivativeInsertion_backgroundDifference_covariantJetNormSq_two_tame_bound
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
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ gB -
              deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨C, hC, hpt⟩ := PalatiniDecomposition.palatiniEndoTermDiff_pointwise_gridWindow (I := I) (M := M) g₀ gB hδ₀
  obtain ⟨B0, B1, hB0, hB1, hgrid⟩ :=
    h2_grid_tame (I := I) (M := M) hDim g₀ C hC
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  apply hgrid P
    (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ gB -
      deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)
    R A hR hA hP2 (topNorm_le (I := I) (M := M) g₀ hA hP3)
  intro i hi x
  simpa only [lowJetGrid, Sobolev.antidiagonalTupleGridWindow,
    Combinatorics.compositionGrid] using
      hpt g₁ P htie hδ_le hδ_nonneg hbound i x

theorem exists_lieCorrectionZeroInsertion_backgroundDifference_covariantJetNormSq_two_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ gB -
              lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨Bt, hBt, htr⟩ := trace_h2 (I := I) (M := M) 1 hDim g₀ hδ₀
  obtain ⟨CO, hCO, hoprod⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 0 3 1
  obtain ⟨BC0, BC1, hBC0, hBC1, hc⟩ :=
    connLow_tame (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨CA, hCA, haprod⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 0 1 2
  let Fix : SmoothCcTensor g₀ 0 3 :=
    Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB -
      Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₀
  let SF : ℝ := ∑ i ∈ Finset.range 3,
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i Fix‖ ^ 2
  let AF : ℝ := Real.sqrt SF
  let sn : ℝ := Real.sqrt (4 * (Module.finrank ℝ E : ℝ))
  let BO : ℝ → ℝ := fun R => CO * Bt R * AF
  let B0 : ℝ → ℝ := fun R => sn * (CA * BC0 R * BO R)
  let B1 : ℝ → ℝ := fun R => sn * (CA * BC1 R * BO R)
  have hSF : 0 ≤ SF := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hsn : 0 ≤ sn := Real.sqrt_nonneg _
  have hsnsq : sn ^ 2 = 4 * (Module.finrank ℝ E : ℝ) := by
    simpa only [sn] using
      Real.sq_sqrt (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hBO : ∀ R : ℝ, 0 ≤ R → 0 ≤ BO R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCO (hBt R hR)) hAF
  refine ⟨B0, B1,
    fun R hR => mul_nonneg hsn
      (mul_nonneg (mul_nonneg hCA (hBC0 R hR)) (hBO R hR)),
    fun R hR => mul_nonneg hsn
      (mul_nonneg (mul_nonneg hCA (hBC1 R hR)) (hBO R hR)), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP
  let BA : ℝ := CA * (BC0 R + BC1 R * A) * BO R
  have hBCaff : 0 ≤ BC0 R + BC1 R * A :=
    add_nonneg (hBC0 R hR) (mul_nonneg (hBC1 R hR) hA)
  have hBA : 0 ≤ BA :=
    mul_nonneg (mul_nonneg hCA hBCaff) (hBO R hR)
  let Tr : SmoothCcTensor g₀ 3 1 :=
    reindexedPureTrace (I := I) (M := M) g₀ g₁ 1 (Equiv.refl _)
  let OD : SmoothCcTensor g₀ 0 1 :=
    deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀ -
      deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ gB
  have hTr : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i Tr‖ ^ 2) ≤ (Bt R) ^ 2 := by
    exact htr g₁ P htie hδ_le hδ_nonneg hbound
      (Equiv.refl _) R hR hP2
  have hFix : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i Fix‖ ^ 2) ≤ AF ^ 2 := by
    change SF ≤ AF ^ 2
    rw [show AF ^ 2 = SF by simp only [AF, Real.sq_sqrt hSF]]
  have hODform :
      OD = OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 Tr Fix := by
    exact TensorHilbert.LieCorrection.ZeroOrder.VectorBundle.deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp
      (I := I) (M := M) g₀ g₁ g₀ gB
  have hOD : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 i OD‖ ^ 2) ≤ (BO R) ^ 2 := by
    rw [hODform]
    exact hoprod Tr Fix (Bt R) AF (hBt R hR) hAF hTr hFix
  have hCAjet : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤ (BC0 R + BC1 R * A) ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [EndomorphismInsertion.norm_iteratedCovGrad_connectionDifferenceRaisedEndomorphism_eq_connectionDifferenceSection (I := I) (M := M) g₀ g₁ i,
          ← EndomorphismInsertion.norm_iteratedCovGrad_connectionDifferenceLoweredCc_eq_connectionDifferenceSection
            (I := I) (M := M) g₀ g₁ i]
      _ ≤ (BC0 R + BC1 R * A) ^ 2 :=
        hc g₁ P htie hδ_le hδ_nonneg hbound R A hR hA hP2 hP
  let AD : SmoothCcTensor g₀ 0 2 :=
    deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g₀ -
      deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ gB
  have hADform :
      AD = OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2
        (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁) OD := by
    dsimp only [AD, OD]
    unfold deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference
    rw [← OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply, ← OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply,
      ← OperatorField.ccOperatorFieldComp_sub_right]
  have hAD : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AD‖ ^ 2) ≤ BA ^ 2 := by
    rw [hADform]
    exact haprod (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁) OD
      (BC0 R + BC1 R * A) (BO R) hBCaff (hBO R hR) hCAjet hOD
  let SD : SmoothCcTensor g₀ 1 1 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
      (TensorHilbert.LieCorrection.ZeroOrder.Coefficient.endoDiffSection (I := I) (M := M) g₀ g₁ gB)
  have hraise_sub (W Z : SmoothCcTensor g₀ 0 2) :
      cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (W - Z) =
        cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 W -
          cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 Z := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro om
    rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
      sub_apply]
    simp only [cometricRaiseSlot0Field_toSection]
    rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
      sub_apply]
    rfl
  have hSDform :
      SD = cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 AD := by
    dsimp only [SD, AD, TensorHilbert.LieCorrection.ZeroOrder.Coefficient.endoDiffSection]
    rw [EndomorphismInsertion.slotInsertEndoCc_sub, EndomorphismInsertion.connectionDifferenceDeTurckVectorFieldInsert_eq_cometricRaise,
      EndomorphismInsertion.connectionDifferenceDeTurckVectorFieldInsert_eq_cometricRaise,
      ← hraise_sub
        (deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference
          (I := I) (M := M) g₀ g₁ g₀)
        (deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference
          (I := I) (M := M) g₀ g₁ gB)]
  have hSD : (∑ i ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i SD‖ ^ 2) ≤ BA ^ 2 := by
    rw [hSDform]
    calc
      _ = ∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i AD‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [EndomorphismInsertion.norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
          (I := I) (M := M) g₀ 0 AD i]
      _ ≤ BA ^ 2 := hAD
  have hraw :
      (∑ i ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ gB -
            lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
        4 * (Module.finrank ℝ E : ℝ) *
          (∑ i ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i SD‖ ^ 2) := by
    calc
      _ ≤ ∑ i ∈ Finset.range 3,
          4 * (Module.finrank ℝ E : ℝ) *
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i SD‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [SD] using
          TensorHilbert.LieCorrection.ZeroOrder.Coefficient.normSq_iteratedCovGrad_lieCorrectionZeroInsertionDiff_le
            (I := I) (M := M) g₀ g₁ gB i
      _ = 4 * (Module.finrank ℝ E : ℝ) *
          (∑ i ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i SD‖ ^ 2) := by
        rw [Finset.mul_sum]
  calc
    _ ≤ 4 * (Module.finrank ℝ E : ℝ) *
        (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i SD‖ ^ 2) := hraw
    _ ≤ 4 * (Module.finrank ℝ E : ℝ) * BA ^ 2 :=
      mul_le_mul_of_nonneg_left hSD
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    _ = (B0 R + B1 R * A) ^ 2 := by
      rw [← hsnsq]
      exact insertion_tame_square sn CA (BC0 R) (BC1 R) (BO R) A

theorem exists_lieCorrectionZeroMixedConnection_backgroundDifference_covariantJetNormSq_two_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ gB -
              lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  obtain ⟨B, hB, hhalf⟩ :=
    amixHalf_tame (I := I) (M := M) hDim g₀ gB hδ₀
  refine ⟨fun _ => 0, fun R => 4 * B R, fun R _ => le_rfl,
    fun R hR => mul_nonneg (by norm_num) (hB R hR), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP
  have h0 := hhalf g₁ P htie hδ_le hδ_nonneg hbound
    lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne R A hR hA hP2 hP
  have h1 := hhalf g₁ P htie hδ_le hδ_nonneg hbound
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) R A hR hA hP2 hP
  have hsum := sum_iteratedCovGrad_normSq_add_le (I := I) (M := M) g₀ 2 2 3
    (bgAmixHalf (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
    (bgAmixHalf (I := I) (M := M) g₀ g₁ gB
      (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))
    (B R * A) (B R * A) h0 h1
  rw [bgAmix_eq (I := I) (M := M) g₀ g₁ gB, DifferentialGeometry.Analysis.Parabolic.RicciLinearization.sum_iteratedCovGrad_norm_sq_two_smul]
  calc
    4 * (∑ i ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (bgAmixHalf (I := I) (M := M) g₀ g₁ gB lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
            bgAmixHalf (I := I) (M := M) g₀ g₁ gB
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))‖ ^ 2) ≤
        4 * (2 * ((B R * A) ^ 2 + (B R * A) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (0 + 4 * B R * A) ^ 2 := by ring





end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.RicciConnectionDifference

end
