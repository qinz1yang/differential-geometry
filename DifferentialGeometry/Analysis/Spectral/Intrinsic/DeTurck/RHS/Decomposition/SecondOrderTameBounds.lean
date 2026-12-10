module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient.RadiusFreeDifference
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.RadiusFreeDifference
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.Field
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.KernelTopOrderBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Residual.RadiusFree
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Grid.H3Bounded

public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (
  riemannianFiberNormSq riemannianFiberNormSq_add_le)

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Connection

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
      [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem edgePair_eq_mono
    (g g1 : SmoothRiemannianMetric I M) (G : SmoothCcTensor g 0 4)
    (sigma : Equiv.Perm (Fin 4)) :
    topOrderPairingCoefficient (I := I) (M := M) g g1 G sigma =
      decompositionKernelContractionMonomialField
        (I := I) (M := M) g g1 G sigma := by
  rw [topOrderPairingCoefficient,
    TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp]
  rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem decompositionMono_smul
    (g g1 : SmoothRiemannianMetric I M) (a : Real)
    (G : SmoothCcTensor g 0 4) (sigma : Equiv.Perm (Fin 4)) :
    decompositionKernelContractionMonomialField
        (I := I) (M := M) g g1 (a • G) sigma =
      a • decompositionKernelContractionMonomialField
        (I := I) (M := M) g g1 G sigma := by
  classical
  refine SmoothCcTensor.ext (DFunLike.ext _ _ (fun x => ?_))
  rw [decompositionKernelContractionMonomialField_toSection,
    SmoothCcTensor.toSection_smul]
  change _ =
    a • (decompositionKernelContractionMonomialField
      (I := I) (M := M) g g1 G sigma).toSection x
  rw [decompositionKernelContractionMonomialField_toSection]
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  change
    Tensor0SSpace.toModel
        (curvatureDecompositionMonomialFrameContraction
          (I := I) (M := M)
          (ccTensorRank4EvalAtUnitZeroSec (I := I) (M := M) g (a • G))
          sigma (smoothOrthoFrame (I := I) g1 x) x D) v =
      a * Tensor0SSpace.toModel
        (curvatureDecompositionMonomialFrameContraction
          (I := I) (M := M)
          (ccTensorRank4EvalAtUnitZeroSec (I := I) (M := M) g G)
          sigma (smoothOrthoFrame (I := I) g1 x) x D) v
  rw [decompositionKernelContractionMonomialFibFixedFrame_toModel,
    decompositionKernelContractionMonomialFibFixedFrame_toModel]
  simp only [ccTensorRank4EvalAtUnitZeroSec, SmoothCcTensor.toSection_smul,
    ContMDiffSection.coe_smul, Pi.smul_apply]
  have hGsmul :
      ((a • (G.toSection x) : TensorRSSpace 0 4 I x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) =
        a • ((G.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) :=
    _root_.smul_apply (G.toSection x) a
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
  have hGmodel (w : Fin 4 -> E) :
      Tensor0SSpace.toModel
          ((a • (G.toSection x) : TensorRSSpace 0 4 I x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w =
        a * Tensor0SSpace.toModel
          ((G.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w := by
    rw [hGsmul, Tensor0SSpace.toModel_smul,
      smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let u : Fin 4 -> E :=
    Fin.cons (smoothOrthoFrame (I := I) g1 x i x : E)
      (Fin.cons (smoothOrthoFrame (I := I) g1 x j x : E) v)
  let w : Fin 4 -> E := fun k => u (sigma k)
  let d : Real :=
    Tensor0SSpace.toModel D
      ![smoothOrthoFrame (I := I) g1 x i x,
        smoothOrthoFrame (I := I) g1 x j x]
  change d * Tensor0SSpace.toModel
      ((a • (G.toSection x) : TensorRSSpace 0 4 I x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w =
    a * (d * Tensor0SSpace.toModel
      ((G.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w)
  calc
    d * Tensor0SSpace.toModel
        ((a • (G.toSection x) : TensorRSSpace 0 4 I x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w =
      d * (a * Tensor0SSpace.toModel
        ((G.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w) :=
      congrArg (fun z : Real => d * z) (hGmodel w)
    _ = a * (d * Tensor0SSpace.toModel
        ((G.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) w) := by
      ring

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem edgePair_smul
    (g g1 : SmoothRiemannianMetric I M) (a : Real)
    (G : SmoothCcTensor g 0 4) (sigma : Equiv.Perm (Fin 4)) :
    topOrderPairingCoefficient (I := I) (M := M) g g1 (a • G) sigma =
      a • topOrderPairingCoefficient (I := I) (M := M) g g1 G sigma := by
  rw [edgePair_eq_mono, edgePair_eq_mono,
    decompositionMono_smul]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem bilin_smul
    (g : SmoothRiemannianMetric I M) (a : Real)
    (A : SmoothCcTensor g 0 2) (x : M)
    (v w : TangentSpace I x) :
    ccTensorBilin (I := I) g (a • A) x v w =
      a * ccTensorBilin (I := I) g A x v w := by
  rw [MetricRealization.Reconstruction.ccTensorBilin_apply, MetricRealization.Reconstruction.ccTensorBilin_apply, MetricRealization.Reconstruction.ccTensorModel_smul,
    smul_apply, smul_eq_mul]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem h2_add_le
    (g : SmoothRiemannianMetric I M) {r s : Nat}
    (A B : SmoothCcTensor g r s) :
    (∑ i ∈ Finset.range 3,
      norm (CovariantGradient.iteratedCovGrad (I := I) g r s i (A + B)) ^ 2) <=
        2 * (∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2) +
        2 * (∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i B) ^ 2) := by
  have hterm : ∀ i ∈ Finset.range 3,
      norm (CovariantGradient.iteratedCovGrad (I := I) g r s i (A + B)) ^ 2 <=
        2 * norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2 +
          2 * norm (CovariantGradient.iteratedCovGrad (I := I) g r s i B) ^ 2 := by
    intro i _
    rw [iteratedCovGrad_add (I := I) g r s i A B]
    have htri := norm_add_le
      (CovariantGradient.iteratedCovGrad (I := I) g r s i A)
      (CovariantGradient.iteratedCovGrad (I := I) g r s i B)
    have hnnA : 0 <= norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) :=
      norm_nonneg _
    have hnnB : 0 <= norm (CovariantGradient.iteratedCovGrad (I := I) g r s i B) :=
      norm_nonneg _
    have hnnAB : 0 <=
        norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A +
          CovariantGradient.iteratedCovGrad (I := I) g r s i B) :=
      norm_nonneg _
    nlinarith only [htri, hnnA, hnnB, hnnAB, sq_nonneg
      (norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) -
        norm (CovariantGradient.iteratedCovGrad (I := I) g r s i B))]
  calc
    (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g r s i (A + B)) ^ 2)
        <= ∑ i ∈ Finset.range 3,
          (2 * norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2 +
            2 * norm (CovariantGradient.iteratedCovGrad (I := I) g r s i B) ^ 2) :=
      Finset.sum_le_sum hterm
    _ = 2 * (∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2) +
        2 * (∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i B) ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem h2_smul_le
    (g : SmoothRiemannianMetric I M) {r s : Nat}
    (a : Real) (A : SmoothCcTensor g r s) (ha : |a| <= 1) :
    (∑ i ∈ Finset.range 3,
      norm (CovariantGradient.iteratedCovGrad (I := I) g r s i (a • A)) ^ 2) <=
        ∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2 := by
  have ha_sq : |a| ^ 2 <= 1 := by
    nlinarith only [ha, abs_nonneg a]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs]
  calc
    (|a| * norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A)) ^ 2 =
        |a| ^ 2 * norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2 := by
      ring
    _ <= 1 * norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2 :=
      mul_le_mul_of_nonneg_right ha_sq (sq_nonneg _)
    _ = norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2 := one_mul _

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem h2_smul_eq
    (g : SmoothRiemannianMetric I M) {r s : Nat}
    (a : Real) (A : SmoothCcTensor g r s) :
    (∑ i ∈ Finset.range 3,
      norm (CovariantGradient.iteratedCovGrad (I := I) g r s i (a • A)) ^ 2) =
        a ^ 2 * (∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2) := by
  calc
    (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g r s i (a • A)) ^ 2) =
      ∑ i ∈ Finset.range 3,
        a ^ 2 * norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    _ = a ^ 2 * (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2) := by
      rw [Finset.mul_sum]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem h2_six_le
    (g : SmoothRiemannianMetric I M) {r s : Nat}
    (A B C D F G : SmoothCcTensor g r s) :
    (∑ i ∈ Finset.range 3,
      norm (CovariantGradient.iteratedCovGrad (I := I) g r s i
        (((A + B) + (C + D)) + (F + G))) ^ 2) <=
      8 * ((∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i A) ^ 2) +
        (∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i B) ^ 2) +
        (∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i C) ^ 2) +
        (∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i D) ^ 2) +
        (∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i F) ^ 2) +
        (∑ i ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g r s i G) ^ 2)) := by
  let h2 : SmoothCcTensor g r s -> Real := fun V =>
    ∑ i ∈ Finset.range 3,
      norm (CovariantGradient.iteratedCovGrad (I := I) g r s i V) ^ 2
  have h2_nonneg (V : SmoothCcTensor g r s) : 0 <= h2 V := by
    dsimp only [h2]
    positivity
  have hAB : h2 (A + B) <= 2 * h2 A + 2 * h2 B := by
    simpa only [h2] using h2_add_le (I := I) g A B
  have hCD : h2 (C + D) <= 2 * h2 C + 2 * h2 D := by
    simpa only [h2] using h2_add_le (I := I) g C D
  have hFG : h2 (F + G) <= 2 * h2 F + 2 * h2 G := by
    simpa only [h2] using h2_add_le (I := I) g F G
  have hABCD :
      h2 ((A + B) + (C + D)) <=
        2 * h2 (A + B) + 2 * h2 (C + D) := by
    simpa only [h2] using h2_add_le (I := I) g (A + B) (C + D)
  have hall :
      h2 (((A + B) + (C + D)) + (F + G)) <=
        2 * h2 ((A + B) + (C + D)) + 2 * h2 (F + G) := by
    simpa only [h2] using
      h2_add_le (I := I) g ((A + B) + (C + D)) (F + G)
  change h2 (((A + B) + (C + D)) + (F + G)) <= _
  calc
    h2 (((A + B) + (C + D)) + (F + G))
        <= 2 * h2 ((A + B) + (C + D)) + 2 * h2 (F + G) := hall
    _ <= 2 * (2 * h2 (A + B) + 2 * h2 (C + D)) +
          2 * (2 * h2 F + 2 * h2 G) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hABCD (by norm_num))
        (mul_le_mul_of_nonneg_left hFG (by norm_num))
    _ <= 2 * (2 * (2 * h2 A + 2 * h2 B) +
          2 * (2 * h2 C + 2 * h2 D)) +
          2 * (2 * h2 F + 2 * h2 G) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (add_le_add
            (mul_le_mul_of_nonneg_left hAB (by norm_num))
            (mul_le_mul_of_nonneg_left hCD (by norm_num)))
          (by norm_num))
        (le_refl _)
    _ <= 8 * (h2 A + h2 B + h2 C + h2 D + h2 F + h2 G) := by
      nlinarith [h2_nonneg F, h2_nonneg G]

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private theorem edgeLie_eq_sum
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (q : Fin 3 -> Equiv.Perm (Fin 4)) (epsilon : Fin 3 -> Real)
    (s : Real) :
    deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ q epsilon s =
      ∑ i : Fin 3, epsilon i • ((1 / 2 : Real) •
        (decompositionKernelContractionMonomialField (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s)
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 (s • T)) (q i) +
          decompositionKernelContractionMonomialField (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s)
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 (s • T))
            ((q i).trans (Equiv.swap (0 : Fin 4) 1)))) := by
  rw [deTurckLieTopOrderPairingFamily]
  simp_rw [← edgePair_eq_mono]
  rw [iteratedCovGrad_smul]
  have hpair (sigma : Equiv.Perm (Fin 4)) :
      topOrderPairingCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s)
          (s • CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) sigma =
        s • topOrderPairingCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s)
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) sigma :=
    edgePair_smul (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) s
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) sigma
  simp_rw [hpair]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  module

theorem exists_decompositionKernelContractionMonomialField_secondOrder_tame_bound
    (hDim : Module.finrank Real E = 3)
    (g : SmoothRiemannianMetric I M) {delta0 : Real}
    (hdelta0_lt : delta0 < 1) :
    ∃ Ctop : Nat -> Real, (∀ i, 0 <= Ctop i) ∧
      ∃ B : Real -> Real, (∀ A, 0 <= A -> 0 <= B A) ∧
        ∀ (g1 : SmoothRiemannianMetric I M)
          (P : SmoothCcTensor g 0 2)
          {delta : Real} (sigma : Equiv.Perm (Fin 4)) (A : Real),
          (∀ (y : M) (v w : TangentSpace I y),
            g1.inner y v w =
              g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) ->
          (∀ (x : M) (v w : TangentSpace I x),
            ccTensorBilin (I := I) g P x v w =
              ccTensorBilin (I := I) g P x w v) ->
          delta <= delta0 ->
          0 <= delta ->
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) delta ->
          0 <= A ->
          (∑ j ∈ Finset.range 4,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P) ^ 2) <= A ^ 2 ->
          (∑ i ∈ Finset.range 3,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
              (decompositionKernelContractionMonomialField
                (I := I) (M := M) g g1
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 P) sigma)) ^ 2) <=
              (∑ i ∈ Finset.range 3,
                Ctop i *
                  norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 2) P) ^ 2) +
                (B A) ^ 2 := by
  obtain ⟨K, hK, hraw⟩ :=
    decompositionKernelContractionMonomialField_top_order_bounds
      (I := I) (M := M) g hdelta0_lt
  let Ctop : Nat -> Real := fun _ =>
    2 * (((1 / (1 - delta0)) ^ 2) ^ 2)
  let C : Nat -> Real := fun i => 2 * K i
  have hCtop : ∀ i, 0 <= Ctop i := fun _ => by
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hC : ∀ i, 0 <= C i := fun i => by
    exact mul_nonneg (by norm_num) (hK i)
  obtain ⟨B, hB, hint⟩ :=
    h2_of_bfg5_top (I := I) (M := M) hDim g Ctop C hC
  refine ⟨Ctop, hCtop, B, hB, ?_⟩
  intro g1 P delta sigma A htie hPsymm hdelta_le hdelta_nonneg hbound hA hPjet
  have hsymm :
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P = P :=
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self
      (I := I) (M := M) g P hPsymm
  exact hint P
    (decompositionKernelContractionMonomialField
      (I := I) (M := M) g g1
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 P) sigma)
    A hA hPjet (fun i hi x => by
      let V : TensorRSSpace 2 (2 + i) I x :=
        (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (decompositionKernelContractionMonomialField
            (I := I) (M := M) g g1
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)) sigma)).toSection x
      let Htop : TensorRSSpace 2 (2 + i) I x :=
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 (6 + i) (2 + i)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g 6 2
            (TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g g1) i i)
          (CovariantGradient.iteratedCovGrad (I := I) g 2 6 i
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
                (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
                  (Equiv.swap (0 : Fin 4) 2 *
                    Equiv.swap (1 : Fin 4) 3 * sigma)
                  (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2
                    (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P))))))).toSection x
      let head : Real :=
        riemannianFiberNormSq (I := I) (M := M) g 0
          (2 + (i + 2)) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 2) P).toSection x)
      let window : Real :=
        Sobolev.boundedFactorGridWindow
          (fun l => riemannianFiberNormSq (I := I) (M := M) g 0
            (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 l P).toSection x))
          (i + 1) (i + 3)
      have hparts :=
        hraw g1 P htie hdelta_le hdelta_nonneg hbound sigma i x
      change
        riemannianFiberNormSq (I := I) (M := M) g 2 (2 + i) x Htop <=
            ((1 / (1 - delta0)) ^ 2) ^ 2 * head ∧
          riemannianFiberNormSq (I := I) (M := M) g 2 (2 + i) x
              (V - Htop) <= K i * window at hparts
      have hadd :=
        riemannianFiberNormSq_add_le
          (I := I) (M := M) g 2 (2 + i) x (V - Htop) Htop
      rw [sub_add_cancel] at hadd
      have hV :
          riemannianFiberNormSq (I := I) (M := M) g 2 (2 + i) x V <=
            Ctop i * head + C i * window := by
        calc
          riemannianFiberNormSq (I := I) (M := M) g 2 (2 + i) x V
              <= 2 * riemannianFiberNormSq
                    (I := I) (M := M) g 2 (2 + i) x (V - Htop) +
                  2 * riemannianFiberNormSq
                    (I := I) (M := M) g 2 (2 + i) x Htop := hadd
          _ <= 2 * (K i * window) +
                2 * ((((1 / (1 - delta0)) ^ 2) ^ 2) * head) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hparts.2 (by norm_num))
              (mul_le_mul_of_nonneg_left hparts.1 (by norm_num))
          _ = Ctop i * head + C i * window := by
            dsimp only [Ctop, C]
            ring
      simpa only [V, hsymm] using hV)

theorem exists_deTurckLieEdgePairingFamily_secondOrder_tame_bound
    (hDim : Module.finrank Real E = 3)
    (g : SmoothRiemannianMetric I M) {delta0 : Real}
    (hdelta0_lt : delta0 < 1) :
    ∃ Ctop : Nat -> Real, (∀ i, 0 <= Ctop i) ∧
      ∃ B : Real -> Real, (∀ A, 0 <= A -> 0 <= B A) ∧
        ∀ (T : SmoothCcTensor g 0 2) {delta : Real},
          (∀ (x : M) (v w : TangentSpace I x),
            ccTensorBilin (I := I) g T x v w =
              ccTensorBilin (I := I) g T x w v) ->
          delta <= delta0 ->
          0 <= delta ->
          (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) delta) ->
          (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g
              (0 : SmoothCcTensor g 0 2)) delta) ->
          ∀ (q : Fin 3 -> Equiv.Perm (Fin 4))
            (epsilon : Fin 3 -> Real),
          (∀ i, |epsilon i| <= 1) ->
          ∀ (s : Real), s ∈ Set.Icc (0 : Real) 1 ->
          ∀ (A : Real), 0 <= A ->
          (∑ j ∈ Finset.range 4,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j (s • T)) ^ 2) <= A ^ 2 ->
          (∑ i ∈ Finset.range 3,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
              (deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ
                q epsilon s)) ^ 2) <=
              (∑ i ∈ Finset.range 3,
                Ctop i *
                  norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
                    (i + 2) (s • T)) ^ 2) +
                (B A) ^ 2 := by
  classical
  obtain ⟨Cmono, hCmono, Bmono, hBmono, hmono⟩ :=
    exists_decompositionKernelContractionMonomialField_secondOrder_tame_bound (I := I) (M := M) hDim g hdelta0_lt
  let Ctop : Nat -> Real := fun i => 40 * Cmono i
  let B : Real -> Real := fun A => 40 * Bmono A
  have hCtop : ∀ i, 0 <= Ctop i := fun i =>
    mul_nonneg (by norm_num) (hCmono i)
  have hB : ∀ A, 0 <= A -> 0 <= B A := fun A hA =>
    mul_nonneg (by norm_num) (hBmono A hA)
  refine ⟨Ctop, hCtop, B, hB, ?_⟩
  intro T delta hTsymm hdelta_le hdelta_nonneg hdelta hdeltaZ
    q epsilon hepsilon s hs A hA hPjet
  let P : SmoothCcTensor g 0 2 := s • T
  let g1 : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
  have hdelta_lt : delta < 1 :=
    lt_of_le_of_lt hdelta_le hdelta0_lt
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := delta) (δ' := delta) :=
    Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g1.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    rw [← show convexPerturbation (I := I) g T 0 s = P by
      rw [convexPerturbation, smul_zero, zero_add]]
    exact metricPerturbationPath_inner_of_mem
      (I := I) g T 0 hdelta hdeltaZ hs_mem y v w
  have hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g P x v w =
        ccTensorBilin (I := I) g P x w v := by
    intro x v w
    dsimp only [P]
    rw [bilin_smul (I := I) (M := M),
      bilin_smul (I := I) (M := M), hTsymm x v w]
  have hs_abs : |s| <= 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  have hscaled_le : |s| * delta <= delta0 := by
    have hscaled_delta : |s| * delta <= delta := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hs_abs hdelta_nonneg
    exact hscaled_delta.trans hdelta_le
  have hscaled_nonneg : 0 <= |s| * delta :=
    mul_nonneg (abs_nonneg s) hdelta_nonneg
  have hboundP :
      DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g P) (|s| * delta) :=
    MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_smul
      (I := I) (M := M) g s T hdelta
  let mono : Equiv.Perm (Fin 4) -> SmoothCcTensor g 2 2 := fun sigma =>
    decompositionKernelContractionMonomialField (I := I) (M := M) g g1
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 P) sigma
  let pair : Fin 3 -> SmoothCcTensor g 2 2 := fun i =>
    mono (q i) + mono ((q i).trans (Equiv.swap (0 : Fin 4) 1))
  let term : Fin 3 -> SmoothCcTensor g 2 2 := fun i =>
    epsilon i • ((1 / 2 : Real) • pair i)
  let head : Real :=
    ∑ i ∈ Finset.range 3,
      Cmono i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
        (i + 2) P) ^ 2
  let D : Real := head + (Bmono A) ^ 2
  have hmono_le : ∀ sigma : Equiv.Perm (Fin 4),
      (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i (mono sigma)) ^ 2) <= D := by
    intro sigma
    exact hmono g1 P (delta := |s| * delta) sigma A
      htie hPsymm hscaled_le hscaled_nonneg hboundP hA hPjet
  have hpair_le : ∀ i : Fin 3,
      (∑ j ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j (pair i)) ^ 2) <=
          4 * D := by
    intro i
    calc
      (∑ j ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j (pair i)) ^ 2)
          <= 2 * (∑ j ∈ Finset.range 3,
              norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                (mono (q i))) ^ 2) +
            2 * (∑ j ∈ Finset.range 3,
              norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                (mono ((q i).trans (Equiv.swap (0 : Fin 4) 1)))) ^ 2) := by
        exact h2_add_le (I := I) g
          (mono (q i))
          (mono ((q i).trans (Equiv.swap (0 : Fin 4) 1)))
      _ <= 2 * D + 2 * D :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hmono_le (q i)) (by norm_num))
          (mul_le_mul_of_nonneg_left
            (hmono_le ((q i).trans (Equiv.swap (0 : Fin 4) 1)))
            (by norm_num))
      _ = 4 * D := by ring
  have hterm_le : ∀ i : Fin 3,
      (∑ j ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j (term i)) ^ 2) <=
          4 * D := by
    intro i
    calc
      (∑ j ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j (term i)) ^ 2)
          <= ∑ j ∈ Finset.range 3,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
              ((1 / 2 : Real) • pair i)) ^ 2 := by
        exact h2_smul_le
          (I := I) g (epsilon i) ((1 / 2 : Real) • pair i)
          (hepsilon i)
      _ <= ∑ j ∈ Finset.range 3,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j (pair i)) ^ 2 :=
        h2_smul_le (I := I) g (1 / 2 : Real) (pair i) (by norm_num)
      _ <= 4 * D := hpair_le i
  have hsum :
      (∑ j ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (term 0 + term 1 + term 2)) ^ 2) <= 40 * D := by
    calc
      (∑ j ∈ Finset.range 3,
          norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
            (term 0 + term 1 + term 2)) ^ 2)
          <= 2 * (∑ j ∈ Finset.range 3,
              norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
                (term 0 + term 1)) ^ 2) +
            2 * (∑ j ∈ Finset.range 3,
              norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j (term 2)) ^ 2) :=
        h2_add_le (I := I) g (term 0 + term 1) (term 2)
      _ <= 2 * (2 * (∑ j ∈ Finset.range 3,
                norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j (term 0)) ^ 2) +
              2 * (∑ j ∈ Finset.range 3,
                norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j (term 1)) ^ 2)) +
            2 * (∑ j ∈ Finset.range 3,
              norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 j (term 2)) ^ 2) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (h2_add_le (I := I) g (term 0) (term 1)) (by norm_num))
          (le_refl _)
      _ <= 2 * (2 * (4 * D) + 2 * (4 * D)) + 2 * (4 * D) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (add_le_add
              (mul_le_mul_of_nonneg_left (hterm_le 0) (by norm_num))
              (mul_le_mul_of_nonneg_left (hterm_le 1) (by norm_num)))
            (by norm_num))
          (mul_le_mul_of_nonneg_left (hterm_le 2) (by norm_num))
      _ = 40 * D := by ring
  rw [edgeLie_eq_sum, Fin.sum_univ_three]
  change
    (∑ i ∈ Finset.range 3,
      norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (term 0 + term 1 + term 2)) ^ 2) <=
      (∑ i ∈ Finset.range 3,
        Ctop i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
          (i + 2) P) ^ 2) + (B A) ^ 2
  calc
    (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (term 0 + term 1 + term 2)) ^ 2)
        <= 40 * D := hsum
    _ = 40 * head + 40 * (Bmono A) ^ 2 := by
      dsimp only [D]
      ring
    _ <= 40 * head + (40 * Bmono A) ^ 2 := by
      gcongr
      nlinarith only [sq_nonneg (Bmono A)]
    _ = (∑ i ∈ Finset.range 3,
          Ctop i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
            (i + 2) P) ^ 2) + (B A) ^ 2 := by
      dsimp only [head, Ctop, B]
      rw [Finset.mul_sum]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro i _
        ring
      · rfl

theorem exists_linearizedRicciConnectionDifferenceOrderZeroCoefficient_secondOrder_tame_bound
    (hDim : Module.finrank Real E = 3)
    (g : SmoothRiemannianMetric I M) {delta0 : Real}
    (hdelta0_lt : delta0 < 1) :
    ∃ Ctop : Nat -> Real, (forall i, 0 <= Ctop i) ∧
      ∃ B : Real -> Real, (forall A, 0 <= A -> 0 <= B A) ∧
        forall (g1 : SmoothRiemannianMetric I M)
          (P : SmoothCcTensor g 0 2)
          {delta : Real} (A : Real),
          (forall (y : M) (v w : TangentSpace I y),
            g1.inner y v w =
              g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) ->
          delta <= delta0 ->
          0 <= delta ->
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) delta ->
          0 <= A ->
          (∑ j ∈ Finset.range 4,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P) ^ 2) <= A ^ 2 ->
          (∑ i ∈ Finset.range 3,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
              (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
                (I := I) (M := M) g g1)) ^ 2) <=
              (∑ i ∈ Finset.range 3,
                Ctop i *
                  norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 2) P) ^ 2) +
                (B A) ^ 2 := by
  obtain ⟨C, hC, hpoint⟩ :=
    linearizedRicciConnectionDifferenceOrder0CoeffField_fiberNormSq_le
      (I := I) (M := M) g hdelta0_lt
  let Ctop : Nat -> Real := fun _ =>
    ((21 / 4 : Real) * (Module.finrank Real E : Real) *
      (1 / (1 - delta0)) ^ 2) ^ 2
  have hCtop : forall i, 0 <= Ctop i := fun _ => by
    exact sq_nonneg _
  obtain ⟨B, hB, hint⟩ :=
    h2_of_bfg5_top (I := I) (M := M) hDim g Ctop C hC
  refine ⟨Ctop, hCtop, B, hB, ?_⟩
  intro g1 P delta A htie hdelta_le hdelta_nonneg hbound hA hPjet
  exact hint P
    (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
      (I := I) (M := M) g g1) A hA hPjet
    (fun i hi x =>
      hpoint g1 P htie hdelta_le hdelta_nonneg hbound i x)

theorem exists_decompositionKernelContractionField_secondOrder_tame_bound
    (hDim : Module.finrank Real E = 3)
    (g : SmoothRiemannianMetric I M) {delta0 : Real}
    (hdelta0_lt : delta0 < 1) :
    ∃ Ctop : Nat -> Real, (∀ i, 0 <= Ctop i) ∧
      ∃ B : Real -> Real, (∀ A, 0 <= A -> 0 <= B A) ∧
        ∀ (g1 : SmoothRiemannianMetric I M)
          (P : SmoothCcTensor g 0 2)
          {delta : Real} (A : Real),
          (∀ (y : M) (v w : TangentSpace I y),
            g1.inner y v w =
              g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) ->
          (∀ (x : M) (v w : TangentSpace I x),
            ccTensorBilin (I := I) g P x v w =
              ccTensorBilin (I := I) g P x w v) ->
          delta <= delta0 ->
          0 <= delta ->
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) delta ->
          0 <= A ->
          (∑ j ∈ Finset.range 4,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P) ^ 2) <= A ^ 2 ->
          (∑ i ∈ Finset.range 3,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
              (decompositionKernelContractionField (I := I) (M := M) g g1
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 P)
                (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
                (Equiv.swap (0 : Fin 4) 2 *
                  Equiv.swap (1 : Fin 4) 3) 1)) ^ 2) <=
              (∑ i ∈ Finset.range 3,
                Ctop i *
                  norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 2) P) ^ 2) +
                (B A) ^ 2 := by
  obtain ⟨C, hC, hpoint⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_decompositionKernelContractionField_le
      (I := I) (M := M) g hdelta0_lt
  let Ctop : Nat -> Real := fun _ =>
    ((23 / 20 : Real) * (Module.finrank Real E : Real) *
      (1 / (1 - delta0)) ^ 2) ^ 2
  have hCtop : ∀ i, 0 <= Ctop i := fun _ => by
    exact sq_nonneg _
  obtain ⟨B, hB, hint⟩ :=
    h2_of_bfg5_top (I := I) (M := M) hDim g Ctop C hC
  refine ⟨Ctop, hCtop, B, hB, ?_⟩
  intro g1 P delta A htie hPsymm hdelta_le hdelta_nonneg hbound hA hPjet
  have hsymm :
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P = P :=
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self
      (I := I) (M := M) g P hPsymm
  exact hint P
    (decompositionKernelContractionField (I := I) (M := M) g g1
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 P)
      (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)
    A hA hPjet
    (fun i hi x => by
      simpa only [Ctop, hsymm] using
        hpoint g1 P htie hdelta_le hdelta_nonneg hbound i x)

theorem exists_ricciOrderZeroBaseCoefficient_secondOrder_tame_bound
    (g : SmoothRiemannianMetric I M) {delta0 : Real}
    (hdelta0_lt : delta0 < 1) :
    ∃ Ktop : Real, 0 <= Ktop ∧
      ∃ B : Real -> Real, (forall A, 0 <= A -> 0 <= B A) ∧
        forall (g1 : SmoothRiemannianMetric I M)
          (P : SmoothCcTensor g 0 2)
          {delta : Real} (A : Real),
          delta <= delta0 ->
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) delta ->
          (forall (y : M) (v w : TangentSpace I y),
            g1.inner y v w =
              g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) ->
          0 <= A ->
          (∑ j ∈ Finset.range 4,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P) ^ 2) <= A ^ 2 ->
          (∑ i ∈ Finset.range 3,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g g1 -
                Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroCurvCoeff (I := I) (M := M) g g1)) ^ 2) <=
              Ktop * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
                (B A) ^ 2 := by
  classical
  obtain ⟨Ktop, hKtop, Klow, hKlow, hbase⟩ :=
    Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Residual.ricciOrderZeroBaseCoeff_summed_l2_radiusFree
      (I := I) (M := M) g 2 hdelta0_lt
  let B : Real -> Real := fun A =>
    Real.sqrt (Ktop * A ^ 2 + Klow * (1 + A ^ 2))
  have hB : forall A, 0 <= A -> 0 <= B A := fun A _ =>
    Real.sqrt_nonneg _
  refine ⟨Ktop, hKtop, B, hB, ?_⟩
  intro g1 P delta A hdelta_le hbound htie hA hPjet
  have hsymm : forall j,
      norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)) ^ 2 <=
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P) ^ 2 := by
    intro j
    have hnorm :=
      norm_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g P j
    nlinarith only [hnorm, norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P)]
  have hlow :
      (∑ j ∈ Finset.range 4,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)) ^ 2) <= A ^ 2 :=
    (Finset.sum_le_sum fun j _ => hsymm j).trans hPjet
  have htop :
      (∑ j ∈ Finset.range 5,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)) ^ 2) <=
        A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 := by
    rw [show 5 = 4 + 1 by omega, Finset.sum_range_succ]
    exact add_le_add hlow (hsymm 4)
  have hraw := hbase g1 P hdelta_le hbound htie
  have hinner :
      0 <= Ktop * A ^ 2 + Klow * (1 + A ^ 2) := by
    exact add_nonneg (mul_nonneg hKtop (sq_nonneg A))
      (mul_nonneg hKlow (by nlinarith only [sq_nonneg A]))
  calc
    (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g g1 -
            Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroCurvCoeff (I := I) (M := M) g g1)) ^ 2)
        <= Ktop * (∑ j ∈ Finset.range 5,
              norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)) ^ 2) +
            Klow * (1 + ∑ j ∈ Finset.range 4,
              norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)) ^ 2) := hraw
    _ <= Ktop *
          (A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
        Klow * (1 + A ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left htop hKtop)
        (mul_le_mul_of_nonneg_left (by nlinarith only [hlow]) hKlow)
    _ = Ktop * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
        (B A) ^ 2 := by
      rw [show (B A) ^ 2 = Ktop * A ^ 2 + Klow * (1 + A ^ 2) by
        exact Real.sq_sqrt hinner]
      ring

theorem exists_deTurckLieConnectionDifferenceDerivativeCoefficient_covariantJetNormSq_two_tame_bound
    (g g_bg : SmoothRiemannianMetric I M) {delta0 : Real}
    (hdelta0_nonneg : 0 <= delta0) (hdelta0_lt : delta0 < 1) :
    ∃ C4 : Real, 0 <= C4 ∧
      ∃ B : Real -> Real, (∀ A, 0 <= A -> 0 <= B A) ∧
        ∀ (g1 : SmoothRiemannianMetric I M)
          (P : SmoothCcTensor g 0 2)
          {delta : Real} (A : Real),
          (∀ (y : M) (v w : TangentSpace I y),
            g1.inner y v w =
              g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) ->
          delta <= delta0 ->
          0 <= delta ->
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) delta ->
          0 <= A ->
          (∑ j ∈ Finset.range 4,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P) ^ 2) <= A ^ 2 ->
          (∑ i ∈ Finset.range 3,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
              (deTurckLieConnectionDifferenceDerivCoeffField
                (I := I) (M := M) g g1 g_bg)) ^ 2) <=
              C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
                (B A) ^ 2 := by
  classical
  have hLambda :
      0 <= (Module.finrank Real E : Real) * delta0 :=
    mul_nonneg (Nat.cast_nonneg _) hdelta0_nonneg
  obtain ⟨Ktop, hKtop, Flow, hFlow, hper⟩ :=
    deTurckLieConnectionDifferenceDerivCoeffField_covariant_l2_tame_bound (I := I) (M := M) g g_bg hdelta0_lt hLambda
  let Kt : Real := ∑ i ∈ Finset.range 3, Ktop i
  let Kl : Real := ∑ i ∈ Finset.range 3, Flow i
  have hKt : 0 <= Kt := by
    exact Finset.sum_nonneg (fun i _ => hKtop i)
  have hKl : 0 <= Kl := by
    exact Finset.sum_nonneg (fun i _ => hFlow i)
  let C4 : Real := Kt + Kl
  have hC4 : 0 <= C4 := add_nonneg hKt hKl
  let B : Real -> Real := fun A =>
    Real.sqrt (Kt * A ^ 2 + Kl * (1 + A ^ 2))
  have hB : ∀ A, 0 <= A -> 0 <= B A :=
    fun A _ => Real.sqrt_nonneg _
  refine ⟨C4, hC4, B, hB, ?_⟩
  intro g1 P delta A htie hdelta_le hdelta_nonneg hbound hA hPjet
  let Ps : SmoothCcTensor g 0 2 := Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P
  have htieS : ∀ (y : M) (v w : TangentSpace I y),
      g1.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g Ps y v w := by
    intro y v w
    simpa only [Ps, ccTensorBilinSymm_ccTensor02Symm] using htie y v w
  have hboundS :
      DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g Ps) delta := by
    exact gFibreOpBound_ccTensor02Symm (I := I) (M := M) g P hbound
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (Ps.toSection x) <=
        ((Module.finrank Real E : Real) * delta0) ^ 2 := by
    intro x
    exact FunctionalAnalysis.TensorField.riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall (I := I) (M := M) g
      hdelta0_nonneg P hdelta_le hdelta_nonneg hbound x
  have hperS : ∀ i,
      norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (deTurckLieConnectionDifferenceDerivCoeffField
            (I := I) (M := M) g g1 g_bg)) ^ 2 <=
        Ktop i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 2) Ps) ^ 2 +
          Flow i * (1 + ∑ j ∈ Finset.range (i + 3),
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) :=
    fun i => hper g1 Ps htieS hdelta_le hdelta_nonneg hboundS hsup i
  have hsymm : ∀ j,
      norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2 <=
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P) ^ 2 := by
    intro j
    have hnorm :=
      norm_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g P j
    dsimp only [Ps]
    nlinarith only [hnorm, norm_nonneg
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P)]
  have hlow :
      (∑ j ∈ Finset.range 4,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) <= A ^ 2 :=
    (Finset.sum_le_sum fun j _ => hsymm j).trans hPjet
  have hfull :
      (∑ j ∈ Finset.range 5,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) <=
        A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 := by
    rw [show 5 = 4 + 1 by omega, Finset.sum_range_succ]
    exact add_le_add hlow (hsymm 4)
  have hterm : ∀ i ∈ Finset.range 3,
      norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (deTurckLieConnectionDifferenceDerivCoeffField
            (I := I) (M := M) g g1 g_bg)) ^ 2 <=
        Ktop i *
            (A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
          Flow i *
            (1 + (A ^ 2 +
              norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2)) := by
    intro i hi
    have hi3 : i < 3 := Finset.mem_range.mp hi
    have htop :
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 2) Ps) ^ 2 <=
          A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 := by
      exact (Finset.single_le_sum
        (f := fun j =>
          norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2)
        (fun j _ => sq_nonneg _)
        (Finset.mem_range.mpr (by omega))).trans hfull
    have hwindow :
        (∑ j ∈ Finset.range (i + 3),
          norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) <=
            A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 := by
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega))
        (fun j _ _ => sq_nonneg _)).trans hfull
    exact (hperS i).trans (add_le_add
      (mul_le_mul_of_nonneg_left htop (hKtop i))
      (mul_le_mul_of_nonneg_left
        (by linarith only [hwindow]) (hFlow i)))
  have hsum :
      (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (deTurckLieConnectionDifferenceDerivCoeffField
            (I := I) (M := M) g g1 g_bg)) ^ 2) <=
        ∑ i ∈ Finset.range 3,
          (Ktop i *
              (A ^ 2 +
                norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
            Flow i *
              (1 + (A ^ 2 +
                norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2))) :=
    Finset.sum_le_sum hterm
  have hinner :
      0 <= Kt * A ^ 2 + Kl * (1 + A ^ 2) :=
    add_nonneg (mul_nonneg hKt (sq_nonneg A))
      (mul_nonneg hKl (by nlinarith only [sq_nonneg A]))
  calc
    (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (deTurckLieConnectionDifferenceDerivCoeffField
            (I := I) (M := M) g g1 g_bg)) ^ 2)
        <= ∑ i ∈ Finset.range 3,
          (Ktop i *
              (A ^ 2 +
                norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
            Flow i *
              (1 + (A ^ 2 +
                norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2))) := hsum
    _ = C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
        (Kt * A ^ 2 + Kl * (1 + A ^ 2)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      change Kt *
          (A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
        Kl *
          (1 + (A ^ 2 +
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2)) =
        C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
          (Kt * A ^ 2 + Kl * (1 + A ^ 2))
      dsimp only [C4]
      ring
    _ = C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
        (B A) ^ 2 := by
      rw [show (B A) ^ 2 = Kt * A ^ 2 + Kl * (1 + A ^ 2) by
        exact Real.sq_sqrt hinner]

theorem exists_deTurckLieCovariantDerivativeInsertion_covariantJetNormSq_two_tame_bound
    (g g_bg : SmoothRiemannianMetric I M) {delta0 : Real}
    (hdelta0_nonneg : 0 <= delta0) (hdelta0_lt : delta0 < 1) :
    ∃ C4 : Real, 0 <= C4 ∧
      ∃ B : Real -> Real, (∀ A, 0 <= A -> 0 <= B A) ∧
        ∀ (g1 : SmoothRiemannianMetric I M)
          (P : SmoothCcTensor g 0 2)
          {delta : Real} (A : Real),
          (∀ (y : M) (v w : TangentSpace I y),
            g1.inner y v w =
              g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) ->
          delta <= delta0 ->
          0 <= delta ->
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) delta ->
          0 <= A ->
          (∑ j ∈ Finset.range 4,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P) ^ 2) <= A ^ 2 ->
          (∑ i ∈ Finset.range 3,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
              (deTurckLieCovariantDerivativeInsertionField
                (I := I) (M := M) g g1 g_bg)) ^ 2) <=
              C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
                (B A) ^ 2 := by
  classical
  let aStar : Nat := 2 * Module.finrank Real E + 10
  have hLambda :
      0 <= (Module.finrank Real E : Real) * delta0 :=
    mul_nonneg (Nat.cast_nonneg _) hdelta0_nonneg
  obtain ⟨Ktop, hKtop, Flow, hFlow, hper⟩ :=
    exists_deTurckLieCovariantDerivativeInsertion_iteratedCovGrad_normSq_perOrder_radiusFree_bound (I := I) (M := M) g g_bg
      aStar hdelta0_lt hLambda
  let Kt : Real := ∑ _i ∈ Finset.range 3, Ktop
  let Kl : Real := ∑ i ∈ Finset.range 3, Flow i
  have hKt : 0 <= Kt := by
    exact Finset.sum_nonneg (fun _ _ => hKtop)
  have hKl : 0 <= Kl := by
    exact Finset.sum_nonneg (fun i _ => hFlow i)
  let C4 : Real := Kt + Kl
  have hC4 : 0 <= C4 := add_nonneg hKt hKl
  let B : Real -> Real := fun A =>
    Real.sqrt (Kt * A ^ 2 + Kl * (1 + A ^ 2))
  have hB : ∀ A, 0 <= A -> 0 <= B A :=
    fun A _ => Real.sqrt_nonneg _
  refine ⟨C4, hC4, B, hB, ?_⟩
  intro g1 P delta A htie hdelta_le hdelta_nonneg hbound hA hPjet
  let Ps : SmoothCcTensor g 0 2 := Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P
  have htieS : ∀ (y : M) (v w : TangentSpace I y),
      g1.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g Ps y v w := by
    intro y v w
    simpa only [Ps, ccTensorBilinSymm_ccTensor02Symm] using htie y v w
  have hboundS :
      DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g Ps) delta := by
    exact gFibreOpBound_ccTensor02Symm (I := I) (M := M) g P hbound
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (Ps.toSection x) <=
        ((Module.finrank Real E : Real) * delta0) ^ 2 := by
    intro x
    exact FunctionalAnalysis.TensorField.riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall (I := I) (M := M) g
      hdelta0_nonneg P hdelta_le hdelta_nonneg hbound x
  have hperS : ∀ i, i < 3 ->
      norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (deTurckLieCovariantDerivativeInsertionField
            (I := I) (M := M) g g1 g_bg)) ^ 2 <=
        Ktop * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 2) Ps) ^ 2 +
          Flow i * (1 + ∑ j ∈ Finset.range (i + 3),
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) := by
    intro i hi
    exact hper g1 Ps htieS hdelta_le hdelta_nonneg hboundS hsup i
      (by dsimp only [aStar]; omega)
  have hsymm : ∀ j,
      norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2 <=
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P) ^ 2 := by
    intro j
    have hnorm :=
      norm_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g P j
    dsimp only [Ps]
    nlinarith only [hnorm, norm_nonneg
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P)]
  have hlow :
      (∑ j ∈ Finset.range 4,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) <= A ^ 2 :=
    (Finset.sum_le_sum fun j _ => hsymm j).trans hPjet
  have hfull :
      (∑ j ∈ Finset.range 5,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) <=
        A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 := by
    rw [show 5 = 4 + 1 by omega, Finset.sum_range_succ]
    exact add_le_add hlow (hsymm 4)
  have hterm : ∀ i ∈ Finset.range 3,
      norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (deTurckLieCovariantDerivativeInsertionField
            (I := I) (M := M) g g1 g_bg)) ^ 2 <=
        Ktop *
            (A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
          Flow i *
            (1 + (A ^ 2 +
              norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2)) := by
    intro i hi
    have hi3 : i < 3 := Finset.mem_range.mp hi
    have htop :
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 2) Ps) ^ 2 <=
          A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 := by
      exact (Finset.single_le_sum
        (f := fun j =>
          norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2)
        (fun j _ => sq_nonneg _)
        (Finset.mem_range.mpr (by omega))).trans hfull
    have hwindow :
        (∑ j ∈ Finset.range (i + 3),
          norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) <=
            A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 := by
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega))
        (fun j _ _ => sq_nonneg _)).trans hfull
    exact (hperS i hi3).trans (add_le_add
      (mul_le_mul_of_nonneg_left htop hKtop)
      (mul_le_mul_of_nonneg_left
        (by linarith only [hwindow]) (hFlow i)))
  have hsum :
      (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (deTurckLieCovariantDerivativeInsertionField
            (I := I) (M := M) g g1 g_bg)) ^ 2) <=
        ∑ i ∈ Finset.range 3,
          (Ktop *
              (A ^ 2 +
                norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
            Flow i *
              (1 + (A ^ 2 +
                norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2))) :=
    Finset.sum_le_sum hterm
  have hinner :
      0 <= Kt * A ^ 2 + Kl * (1 + A ^ 2) :=
    add_nonneg (mul_nonneg hKt (sq_nonneg A))
      (mul_nonneg hKl (by nlinarith only [sq_nonneg A]))
  calc
    (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (deTurckLieCovariantDerivativeInsertionField
            (I := I) (M := M) g g1 g_bg)) ^ 2)
        <= ∑ i ∈ Finset.range 3,
          (Ktop *
              (A ^ 2 +
                norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
            Flow i *
              (1 + (A ^ 2 +
                norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2))) := hsum
    _ = C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
        (Kt * A ^ 2 + Kl * (1 + A ^ 2)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      change Kt *
          (A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
        Kl *
          (1 + (A ^ 2 +
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2)) =
        C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
          (Kt * A ^ 2 + Kl * (1 + A ^ 2))
      dsimp only [C4]
      ring
    _ = C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
        (B A) ^ 2 := by
      rw [show (B A) ^ 2 = Kt * A ^ 2 + Kl * (1 + A ^ 2) by
        exact Real.sq_sqrt hinner]

theorem exists_lieCorrectionZeroCoefficient_secondOrder_tame_bound
    (g g_bg : SmoothRiemannianMetric I M) {delta0 : Real}
    (hdelta0_nonneg : 0 <= delta0) (hdelta0_lt : delta0 < 1) :
    ∃ C4 : Real, 0 <= C4 ∧
      ∃ B : Real -> Real, (∀ A, 0 <= A -> 0 <= B A) ∧
        ∀ (g1 : SmoothRiemannianMetric I M)
          (P : SmoothCcTensor g 0 2)
          {delta : Real} (A : Real),
          (∀ (y : M) (v w : TangentSpace I y),
            g1.inner y v w =
              g.inner y v w + ccTensorBilinSymm (I := I) g P y v w) ->
          delta <= delta0 ->
          0 <= delta ->
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) delta ->
          0 <= A ->
          (∑ j ∈ Finset.range 4,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P) ^ 2) <= A ^ 2 ->
          (∑ i ∈ Finset.range 3,
            norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
              (lieCorrectionZeroField (I := I) (M := M) g g1 g_bg)) ^ 2) <=
              C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
                (B A) ^ 2 := by
  classical
  let aStar : Nat := 2 * Module.finrank Real E + 10
  have hLambda :
      0 <= (Module.finrank Real E : Real) * delta0 :=
    mul_nonneg (Nat.cast_nonneg _) hdelta0_nonneg
  obtain ⟨Atop, hAtop, Alow, hAlow, hper⟩ :=
    TensorHilbert.LieCorrection.ZeroOrder.Coefficient.lieCorrectionZeroField_per_order_l2_radius_free
      (I := I) (M := M) g g_bg aStar hdelta0_lt hLambda
  let Kt : Real := ∑ i ∈ Finset.range 3, Atop i
  let Kl : Real := ∑ i ∈ Finset.range 3, Alow i
  have hKt : 0 <= Kt := by
    exact Finset.sum_nonneg (fun i _ => hAtop i)
  have hKl : 0 <= Kl := by
    exact Finset.sum_nonneg (fun i _ => hAlow i)
  let C4 : Real := Kt
  have hC4 : 0 <= C4 := hKt
  let B : Real -> Real := fun A =>
    Real.sqrt (Kt * A ^ 2 + Kl * (1 + A ^ 2))
  have hB : ∀ A, 0 <= A -> 0 <= B A :=
    fun A _ => Real.sqrt_nonneg _
  refine ⟨C4, hC4, B, hB, ?_⟩
  intro g1 P delta A htie hdelta_le hdelta_nonneg hbound hA hPjet
  let Ps : SmoothCcTensor g 0 2 := Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (Ps.toSection x) <=
        ((Module.finrank Real E : Real) * delta0) ^ 2 := by
    intro x
    exact FunctionalAnalysis.TensorField.riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall (I := I) (M := M) g
      hdelta0_nonneg P hdelta_le hdelta_nonneg hbound x
  have hperS : ∀ i, i < 3 ->
      norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (lieCorrectionZeroField (I := I) (M := M) g g1 g_bg)) ^ 2 <=
        Atop i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 2) Ps) ^ 2 +
          Alow i * (1 + ∑ j ∈ Finset.range (i + 2),
            norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) := by
    intro i hi
    exact hper g1 P hdelta_le hdelta_nonneg hbound htie hsup i
      (by dsimp only [aStar]; omega)
  have hsymm : ∀ j,
      norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2 <=
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P) ^ 2 := by
    intro j
    have hnorm :=
      norm_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g P j
    dsimp only [Ps]
    nlinarith only [hnorm, norm_nonneg
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P)]
  have hlow :
      (∑ j ∈ Finset.range 4,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) <= A ^ 2 :=
    (Finset.sum_le_sum fun j _ => hsymm j).trans hPjet
  have hfull :
      (∑ j ∈ Finset.range 5,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) <=
        A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 := by
    rw [show 5 = 4 + 1 by omega, Finset.sum_range_succ]
    exact add_le_add hlow (hsymm 4)
  have hterm : ∀ i ∈ Finset.range 3,
      norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (lieCorrectionZeroField (I := I) (M := M) g g1 g_bg)) ^ 2 <=
        Atop i *
            (A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
          Alow i * (1 + A ^ 2) := by
    intro i hi
    have hi3 : i < 3 := Finset.mem_range.mp hi
    have htop :
        norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 2) Ps) ^ 2 <=
          A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 := by
      exact (Finset.single_le_sum
        (f := fun j =>
          norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2)
        (fun j _ => sq_nonneg _)
        (Finset.mem_range.mpr (by omega))).trans hfull
    have hwindow :
        (∑ j ∈ Finset.range (i + 2),
          norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Ps) ^ 2) <= A ^ 2 := by
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega))
        (fun j _ _ => sq_nonneg _)).trans hlow
    exact (hperS i hi3).trans (add_le_add
      (mul_le_mul_of_nonneg_left htop (hAtop i))
      (mul_le_mul_of_nonneg_left
        (by linarith only [hwindow]) (hAlow i)))
  have hsum :
      (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (lieCorrectionZeroField (I := I) (M := M) g g1 g_bg)) ^ 2) <=
        ∑ i ∈ Finset.range 3,
          (Atop i *
              (A ^ 2 +
                norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
            Alow i * (1 + A ^ 2)) :=
    Finset.sum_le_sum hterm
  have hinner :
      0 <= Kt * A ^ 2 + Kl * (1 + A ^ 2) :=
    add_nonneg (mul_nonneg hKt (sq_nonneg A))
      (mul_nonneg hKl (by nlinarith only [sq_nonneg A]))
  calc
    (∑ i ∈ Finset.range 3,
        norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
          (lieCorrectionZeroField (I := I) (M := M) g g1 g_bg)) ^ 2)
        <= ∑ i ∈ Finset.range 3,
          (Atop i *
              (A ^ 2 +
                norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
            Alow i * (1 + A ^ 2)) := hsum
    _ = C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
        (Kt * A ^ 2 + Kl * (1 + A ^ 2)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      change Kt *
          (A ^ 2 + norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2) +
        Kl * (1 + A ^ 2) =
          C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
            (Kt * A ^ 2 + Kl * (1 + A ^ 2))
      dsimp only [C4]
      ring
    _ = C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
        (B A) ^ 2 := by
      rw [show (B A) ^ 2 = Kt * A ^ 2 + Kl * (1 + A ^ 2) by
        exact Real.sq_sqrt hinner]

private theorem rhsDecompositionZero_tame_collect
    (S : Finset Nat) (c k p x : Nat -> Real)
    (d e l z bc bk bd be bl bp : Real) :
    8 * (4 * ((∑ i ∈ S, c i * x i) + bc ^ 2) +
      4 * ((∑ i ∈ S, k i * x i) + bk ^ 2) +
      (d * z + bd ^ 2) + (e * z + be ^ 2) +
      (l * z + bl ^ 2) + ((∑ i ∈ S, p i * x i) + bp ^ 2)) =
      (∑ i ∈ S, (32 * c i + 32 * k i + 8 * p i) * x i) +
        (8 * d + 8 * e + 8 * l) * z +
        (32 * bc ^ 2 + 32 * bk ^ 2 + 8 * bd ^ 2 +
          8 * be ^ 2 + 8 * bl ^ 2 + 8 * bp ^ 2) := by
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem exists_rhsDecompositionZero_secondOrder_tame_bound
    (hDim : Module.finrank Real E = 3)
    (g g_bg : SmoothRiemannianMetric I M) {delta0 : Real}
    (hdelta0_nonneg : 0 <= delta0) (hdelta0_lt : delta0 < 1) :
    ∃ Ctop : Nat -> Real, (∀ i, 0 <= Ctop i) ∧
      ∃ C4 : Real, 0 <= C4 ∧
        ∃ B : Real -> Real, (∀ A, 0 <= A -> 0 <= B A) ∧
          ∀ (T : SmoothCcTensor g 0 2) {delta : Real},
            (∀ (x : M) (v w : TangentSpace I x),
              ccTensorBilin (I := I) g T x v w =
                ccTensorBilin (I := I) g T x w v) ->
            delta <= delta0 ->
            0 <= delta ->
            (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g T) delta) ->
            (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
              (ccTensorBilinSymm (I := I) g
                (0 : SmoothCcTensor g 0 2)) delta) ->
            ∀ (s : Real), s ∈ Set.Icc (0 : Real) 1 ->
            ∀ (A : Real), 0 <= A ->
            (∑ j ∈ Finset.range 4,
              norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j (s • T)) ^ 2) <=
                A ^ 2 ->
            (∑ i ∈ Finset.range 3,
              norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
                (rhsDecomposition0 (I := I) (M := M) g g_bg T
                  hdelta hdeltaZ s)) ^ 2) <=
              (∑ i ∈ Finset.range 3,
                Ctop i *
                  norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
                    (i + 2) (s • T)) ^ 2) +
                C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
                  4 (s • T)) ^ 2 +
                (B A) ^ 2 := by
  classical
  obtain ⟨Cc, hCc, Bc, hBc, hconn⟩ :=
    exists_linearizedRicciConnectionDifferenceOrderZeroCoefficient_secondOrder_tame_bound (I := I) (M := M)
      hDim g hdelta0_lt
  obtain ⟨Ck, hCk, Bk, hBk, hker⟩ :=
    exists_decompositionKernelContractionField_secondOrder_tame_bound (I := I) (M := M)
      hDim g hdelta0_lt
  obtain ⟨Cd, hCd, Bd, hBd, hdLa⟩ :=
    exists_deTurckLieConnectionDifferenceDerivativeCoefficient_covariantJetNormSq_two_tame_bound (I := I) (M := M)
      g g_bg hdelta0_nonneg hdelta0_lt
  obtain ⟨Ce, hCe, Be, hBe, hdLb⟩ :=
    exists_deTurckLieCovariantDerivativeInsertion_covariantJetNormSq_two_tame_bound (I := I) (M := M)
      g g_bg hdelta0_nonneg hdelta0_lt
  obtain ⟨Cl, hCl, Bl, hBl, hlc⟩ :=
    exists_lieCorrectionZeroCoefficient_secondOrder_tame_bound (I := I) (M := M)
      g g_bg hdelta0_nonneg hdelta0_lt
  obtain ⟨Cp, hCp, Bp, hBp, hpair⟩ :=
    exists_deTurckLieEdgePairingFamily_secondOrder_tame_bound (I := I) (M := M)
      hDim g hdelta0_lt
  let Ctop : Nat -> Real := fun i =>
    32 * Cc i + 32 * Ck i + 8 * Cp i
  let C4 : Real := 8 * Cd + 8 * Ce + 8 * Cl
  let L : Real -> Real := fun A =>
    32 * (Bc A) ^ 2 + 32 * (Bk A) ^ 2 +
      8 * (Bd A) ^ 2 + 8 * (Be A) ^ 2 +
      8 * (Bl A) ^ 2 + 8 * (Bp A) ^ 2
  let B : Real -> Real := fun A => Real.sqrt (L A)
  have hCtop : ∀ i, 0 <= Ctop i := fun i => by
    exact add_nonneg
      (add_nonneg
        (mul_nonneg (by norm_num) (hCc i))
        (mul_nonneg (by norm_num) (hCk i)))
      (mul_nonneg (by norm_num) (hCp i))
  have hC4 : 0 <= C4 := by
    exact add_nonneg
      (add_nonneg
        (mul_nonneg (by norm_num) hCd)
        (mul_nonneg (by norm_num) hCe))
      (mul_nonneg (by norm_num) hCl)
  have hL : ∀ A, 0 <= L A := fun A => by
    dsimp only [L]
    positivity
  have hB : ∀ A, 0 <= A -> 0 <= B A := fun A _ => by
    exact Real.sqrt_nonneg _
  refine ⟨Ctop, hCtop, C4, hC4, B, hB, ?_⟩
  intro T delta hTsymm hdelta_le hdelta_nonneg hdelta hdeltaZ
    s hs A hA hPjet
  let P : SmoothCcTensor g 0 2 := s • T
  let g1 : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
  have hdelta_lt : delta < 1 :=
    lt_of_le_of_lt hdelta_le hdelta0_lt
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := delta) (δ' := delta) :=
    Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g1.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    rw [← show convexPerturbation (I := I) g T 0 s = P by
      rw [convexPerturbation, smul_zero, zero_add]]
    exact metricPerturbationPath_inner_of_mem
      (I := I) g T 0 hdelta hdeltaZ hs_mem y v w
  have hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g P x v w =
        ccTensorBilin (I := I) g P x w v := by
    intro x v w
    dsimp only [P]
    rw [bilin_smul (I := I) (M := M),
      bilin_smul (I := I) (M := M), hTsymm x v w]
  have hs_abs : |s| <= 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  have hscaled_le : |s| * delta <= delta0 := by
    have hscaled_delta : |s| * delta <= delta := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hs_abs hdelta_nonneg
    exact hscaled_delta.trans hdelta_le
  have hscaled_nonneg : 0 <= |s| * delta :=
    mul_nonneg (abs_nonneg s) hdelta_nonneg
  have hboundP :
      DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g P) (|s| * delta) :=
    MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_smul
      (I := I) (M := M) g s T hdelta
  let conn : SmoothCcTensor g 2 2 :=
    Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g g1
  let ker : SmoothCcTensor g 2 2 :=
    decompositionKernelContractionField (I := I) (M := M) g g1
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 P)
      (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1
  let deTurckLieConnectionDifferenceDerivative : SmoothCcTensor g 2 2 :=
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g g1 g_bg
  let deTurckLieCovariantDerivativeInsertion : SmoothCcTensor g 2 2 :=
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g g1 g_bg
  let lc : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroField (I := I) (M := M) g g1 g_bg
  let pair : SmoothCcTensor g 2 2 :=
    deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ
      lieDecompositionQ lieDecompositionEps s
  let H2 : SmoothCcTensor g 2 2 -> Real := fun V =>
    ∑ i ∈ Finset.range 3,
      norm (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i V) ^ 2
  have hconn0 :
      H2 conn <=
        (∑ i ∈ Finset.range 3,
          Cc i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
            (i + 2) P) ^ 2) + (Bc A) ^ 2 := by
    exact hconn g1 P (delta := |s| * delta) A htie
      hscaled_le hscaled_nonneg hboundP hA hPjet
  have hker0 :
      H2 ker <=
        (∑ i ∈ Finset.range 3,
          Ck i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
            (i + 2) P) ^ 2) + (Bk A) ^ 2 := by
    exact hker g1 P (delta := |s| * delta) A htie hPsymm
      hscaled_le hscaled_nonneg hboundP hA hPjet
  have hdla0 :
      H2 deTurckLieConnectionDifferenceDerivative <=
        Cd * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
          (Bd A) ^ 2 := by
    exact hdLa g1 P (delta := |s| * delta) A htie
      hscaled_le hscaled_nonneg hboundP hA hPjet
  have hdlb0 :
      H2 deTurckLieCovariantDerivativeInsertion <=
        Ce * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
          (Be A) ^ 2 := by
    exact hdLb g1 P (delta := |s| * delta) A htie
      hscaled_le hscaled_nonneg hboundP hA hPjet
  have hlieCorrectionZero :
      H2 lc <=
        Cl * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
          (Bl A) ^ 2 := by
    exact hlc g1 P (delta := |s| * delta) A htie
      hscaled_le hscaled_nonneg hboundP hA hPjet
  have heps : ∀ i, |lieDecompositionEps i| <= 1 := by
    intro i
    fin_cases i <;> norm_num [lieDecompositionEps]
  have hpair0 :
      H2 pair <=
        (∑ i ∈ Finset.range 3,
          Cp i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
            (i + 2) P) ^ 2) + (Bp A) ^ 2 := by
    exact hpair T hTsymm hdelta_le hdelta_nonneg hdelta hdeltaZ
      lieDecompositionQ lieDecompositionEps heps s hs A hA hPjet
  have hconnS :
      H2 ((-2 : Real) • conn) <=
        4 * ((∑ i ∈ Finset.range 3,
          Cc i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
            (i + 2) P) ^ 2) + (Bc A) ^ 2) := by
    rw [show H2 ((-2 : Real) • conn) = 4 * H2 conn by
      calc
        H2 ((-2 : Real) • conn) = (-2 : Real) ^ 2 * H2 conn := by
          exact h2_smul_eq (I := I) g (-2 : Real) conn
        _ = 4 * H2 conn := by norm_num]
    exact mul_le_mul_of_nonneg_left hconn0 (by norm_num)
  have hkerS :
      H2 ((-2 : Real) • ker) <=
        4 * ((∑ i ∈ Finset.range 3,
          Ck i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
            (i + 2) P) ^ 2) + (Bk A) ^ 2) := by
    rw [show H2 ((-2 : Real) • ker) = 4 * H2 ker by
      calc
        H2 ((-2 : Real) • ker) = (-2 : Real) ^ 2 * H2 ker := by
          exact h2_smul_eq (I := I) g (-2 : Real) ker
        _ = 4 * H2 ker := by norm_num]
    exact mul_le_mul_of_nonneg_left hker0 (by norm_num)
  have hpairN : H2 (-pair) <=
      (∑ i ∈ Finset.range 3,
        Cp i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
          (i + 2) P) ^ 2) + (Bp A) ^ 2 := by
    rw [show H2 (-pair) = H2 pair by
      rw [show -pair = (-1 : Real) • pair from (neg_one_smul Real pair).symm]
      calc
        H2 ((-1 : Real) • pair) = (-1 : Real) ^ 2 * H2 pair := by
          exact h2_smul_eq (I := I) g (-1 : Real) pair
        _ = H2 pair := by norm_num]
    exact hpair0
  have hrhs :
      rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ s =
        ((((-2 : Real) • conn + (-2 : Real) • ker) + (deTurckLieConnectionDifferenceDerivative + deTurckLieCovariantDerivativeInsertion)) +
          (lc + (-pair))) := by
    rw [rhsDecomposition_eq (I := I) (M := M)
      g g_bg T hdelta hdeltaZ hTsymm hdelta_lt s hs]
    dsimp only [conn, ker, deTurckLieConnectionDifferenceDerivative, deTurckLieCovariantDerivativeInsertion, lc, pair, P, g1]
    simp only [sub_eq_add_neg, neg_smul, add_assoc]
  let big : SmoothCcTensor g 2 2 :=
    ((((-2 : Real) • conn + (-2 : Real) • ker) + (deTurckLieConnectionDifferenceDerivative + deTurckLieCovariantDerivativeInsertion)) +
      (lc + (-pair)))
  have hsix :
      H2 big <=
        8 * (H2 ((-2 : Real) • conn) + H2 ((-2 : Real) • ker) +
          H2 deTurckLieConnectionDifferenceDerivative + H2 deTurckLieCovariantDerivativeInsertion + H2 lc + H2 (-pair)) := by
    exact h2_six_le (I := I) g
      ((-2 : Real) • conn) ((-2 : Real) • ker) deTurckLieConnectionDifferenceDerivative deTurckLieCovariantDerivativeInsertion lc (-pair)
  rw [show rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ s = big from hrhs]
  calc
    H2 big
        <= 8 * (H2 ((-2 : Real) • conn) + H2 ((-2 : Real) • ker) +
          H2 deTurckLieConnectionDifferenceDerivative + H2 deTurckLieCovariantDerivativeInsertion + H2 lc + H2 (-pair)) := hsix
    _ <= 8 * (
        4 * ((∑ i ∈ Finset.range 3,
          Cc i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
            (i + 2) P) ^ 2) + (Bc A) ^ 2) +
        4 * ((∑ i ∈ Finset.range 3,
          Ck i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
            (i + 2) P) ^ 2) + (Bk A) ^ 2) +
        (Cd * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
          (Bd A) ^ 2) +
        (Ce * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
          (Be A) ^ 2) +
        (Cl * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
          (Bl A) ^ 2) +
        ((∑ i ∈ Finset.range 3,
          Cp i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
            (i + 2) P) ^ 2) + (Bp A) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add
          (add_le_add
            (add_le_add
              (add_le_add (add_le_add hconnS hkerS) hdla0) hdlb0)
            hlieCorrectionZero)
          hpairN)
        (by norm_num)
    _ = (∑ i ∈ Finset.range 3,
          Ctop i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
            (i + 2) P) ^ 2) +
        C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2 +
        (B A) ^ 2 := by
      rw [show (B A) ^ 2 = L A by
        dsimp only [B]
        exact Real.sq_sqrt (hL A)]
      exact rhsDecompositionZero_tame_collect (Finset.range 3) Cc Ck Cp
        (fun i => norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 2) P) ^ 2)
        Cd Ce Cl (norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 P) ^ 2)
        (Bc A) (Bk A) (Bd A) (Be A) (Bl A) (Bp A)
    _ = (∑ i ∈ Finset.range 3,
          Ctop i * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2
            (i + 2) (s • T)) ^ 2) +
        C4 * norm (CovariantGradient.iteratedCovGrad (I := I) g 0 2 4 (s • T)) ^ 2 +
        (B A) ^ 2 := by
      rfl

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition
