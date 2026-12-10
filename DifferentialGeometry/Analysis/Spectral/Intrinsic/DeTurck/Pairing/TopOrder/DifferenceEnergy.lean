module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.EnergyPairing
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.RaisedGrid

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right tensorInnerPointwise_sq_le_mul)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
theorem topOrderDifferenceCoefficient_riemannianFiberNormSq (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ}, δ < 1 / 2 → 0 ≤ δ →
        (∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ T y v w) →
        DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ →
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
              ((edgeTermCoeff (I := I) (M := M) g₀ g₁).toSection x) ≤
            C ^ 2 *
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
                ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) := by
  classical
  let Φ : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2
  obtain ⟨K, hK0, hK⟩ :=
    OperatorField.exists_uniform_riemannianFiberNormSq_operatorFieldComposition_le
      (I := I) (M := M) g₀ 3 4 2 Φ
  obtain ⟨A, hA0, hA⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ (show (1 / 2 : ℝ) < 1 by norm_num)
  let fr : ℝ := Module.finrank ℝ E
  let B : ℝ := K * (fr ^ 2 * A 1)
  have hfr0 : 0 ≤ fr := by
    dsimp [fr]
    positivity
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg hK0 (mul_nonneg (sq_nonneg fr) (hA0 1))
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  intro g₁ T δ hδ hδ0 htie hbound x
  let Λ := metricComparisonDifferenceEndomorphismField (I := I) (M := M) g₀ g₁
  let W : SmoothCcTensor g₀ 3 4 :=
    covGrad (I := I) (M := M) g₀ 3 3
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 2 Λ)
  have hgrid := hA g₁ T htie (le_of_lt hδ) hδ0 hbound 1 x
  have hgrid' :
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((covGrad (I := I) (M := M) g₀ 1 1
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 Λ)).toSection x) ≤
        A 1 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) := by
    dsimp only [Λ]
    have hcongr {a b : ℕ} (h : a = b) {Y : SmoothCcTensor g₀ 0 a}
        {Z : SmoothCcTensor g₀ 0 b} (hYZ : HEq Y Z) :
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 a x (Y.toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 b x (Z.toSection x) := by
      subst h
      rw [eq_of_heq hYZ]
    have hone : (![1] : Fin 1 → ℕ) 0 = 1 := by rfl
    have hiter :
        HEq (iteratedCovGrad (I := I) g₀ 0 2 ((![1] : Fin 1 → ℕ) 0) T)
          (iteratedCovGrad (I := I) g₀ 0 2 1 T) := by
      cases hone
      exact HEq.rfl
    have hnorm :
        riemannianFiberNormSq (I := I) (M := M) g₀ 0
            (2 + (![1] : Fin 1 → ℕ) 0) x
            ((iteratedCovGrad (I := I) g₀ 0 2 ((![1] : Fin 1 → ℕ) 0) T).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) := by
      exact hcongr (by omega) hiter
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hgrid
    rw [show Finset.Nat.antidiagonalTuple 0 1 = ∅ from
      Finset.Nat.antidiagonalTuple_zero_succ 0] at hgrid
    rw [show Finset.Nat.antidiagonalTuple 1 1 = {![1]} from
      Finset.Nat.antidiagonalTuple_one 1] at hgrid
    simp only [Finset.sum_empty, Finset.sum_singleton, zero_add] at hgrid
    rw [Fin.prod_univ_one, hnorm] at hgrid
    simpa [iteratedCovGrad_succ, iteratedCovGrad_zero] using hgrid
  have hslot := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
    (I := I) (M := M) g₀ 2 Λ 1 x
  have hW :
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          (W.toSection x) ≤
        fr ^ 2 * A 1 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) := by
    have hslot' :
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
            (W.toSection x) ≤
          fr ^ 2 *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
              ((covGrad (I := I) (M := M) g₀ 1 1
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 Λ)).toSection x) := by
      simpa [W, fr] using hslot
    calc
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x (W.toSection x)
          ≤ fr ^ 2 *
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
                ((covGrad (I := I) (M := M) g₀ 1 1
                  (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 Λ)).toSection x) := hslot'
      _ ≤ fr ^ 2 *
          (A 1 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x)) :=
        mul_le_mul_of_nonneg_left hgrid' (sq_nonneg fr)
      _ = fr ^ 2 * A 1 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) := by ring
  have happ := hK W x
  rw [edgeTermCoeff, SmoothCcTensor.toSection_neg]
  change riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
      (-((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2 Φ W).toSection x)) ≤ _
  rw [riemannianFiberNormSq_neg_fib (I := I) (M := M) g₀ 3 2 x]
  calc
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
        ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2 Φ W).toSection x)
        ≤ K * riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          (W.toSection x) := happ
    _ ≤ K * (fr ^ 2 * A 1 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x)) :=
      mul_le_mul_of_nonneg_left hW hK0
    _ = B * riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) := by
      simp only [B]
      ring
    _ = (Real.sqrt B) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) := by
      rw [Real.sq_sqrt hB0]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem edgePair_point_le
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {C δ : ℝ}
    (hC0 : 0 ≤ C) (hδ0 : 0 ≤ δ)
    (hT : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
          ((Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 * δ ^ 2)
    (hF : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
          ((edgeTermCoeff (I := I) (M := M) g₀ g₁).toSection x) ≤
        C ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x))
    (x : M) :
    |tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
        ((Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toFun x)
        ((OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
          (edgeTermCoeff (I := I) (M := M) g₀ g₁)
          (iteratedCovGrad (I := I) g₀ 0 2 1 T)).toFun x)| ≤
      (Module.finrank ℝ E : ℝ) * C * δ *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) := by
  classical
  let S := (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x
  let D := (iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x
  let F := (edgeTermCoeff (I := I) (M := M) g₀ g₁).toSection x
  let U :=
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
      (edgeTermCoeff (I := I) (M := M) g₀ g₁)
      (iteratedCovGrad (I := I) g₀ 0 2 1 T)).toSection x
  let d : ℝ := Module.finrank ℝ E
  let q : ℝ := riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x D
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hq0 : 0 ≤ q :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 3 x D
  have hS0 :
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x S ≤ d ^ 2 * δ ^ 2 := by
    simpa [S, d] using hT x
  have hU0 :
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x U ≤ C ^ 2 * q ^ 2 := by
    have happ :
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x U ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x F * q := by
      dsimp only [U, F, q]
      rw [OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
      exact FunctionalAnalysis.TensorField.riemannianFiberNormSq_comp_le_mul
        (I := I) (M := M) g₀ 3 2 x _ _
    calc
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x U
          ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x F * q := happ
      _ ≤ (C ^ 2 * q) * q :=
        mul_le_mul_of_nonneg_right (by simpa [F, q, D] using hF x) hq0
      _ = C ^ 2 * q ^ 2 := by ring
  have hcs := tensorInnerPointwise_sq_le_mul
    (I := I) (M := M) g₀ 0 2 x
      (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)
  have hcs' :
      (tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
        (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)) ^ 2 ≤
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x S *
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x U := by
    simpa [riemannianFiberNormSq_eq_tensorInnerPointwise] using hcs
  have hprod :
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x S *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x U ≤
        (d * C * δ * q) ^ 2 := by
    calc
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x S *
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x U
          ≤ (d ^ 2 * δ ^ 2) * (C ^ 2 * q ^ 2) :=
        mul_le_mul hS0 hU0
          (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 2 x U)
          (by positivity)
      _ = (d * C * δ * q) ^ 2 := by ring
  have hsq := hcs'.trans hprod
  have hrhs0 : 0 ≤ d * C * δ * q := by positivity
  change |tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
      (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)| ≤ d * C * δ * q
  apply le_of_sq_le_sq
  · simpa only [sq_abs] using hsq
  · exact hrhs0

omit [I.Boundaryless] in
theorem topOrderDifference_remainder_bound (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ}, δ < 1 / 2 → 0 ≤ δ →
        (∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ T y v w) →
        DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ →
        Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T = T →
        |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2 T.toFun
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
            (edgeTermCoeff (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 1 T)).toFun| ≤
          C * δ *
            ‖SmoothCcTensor.toL2
              (iteratedCovGrad (I := I) g₀ 0 2 1 T)‖ ^ 2 := by
  classical
  obtain ⟨C₀, hC₀0, hC₀⟩ := topOrderDifferenceCoefficient_riemannianFiberNormSq (I := I) (M := M) g₀
  let C : ℝ := (Module.finrank ℝ E : ℝ) * C₀
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC0, ?_⟩
  intro g₁ T δ hδ hδ0 htie hbound hsymm
  let U : SmoothCcTensor g₀ 0 2 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
      (edgeTermCoeff (I := I) (M := M) g₀ g₁)
      (iteratedCovGrad (I := I) g₀ 0 2 1 T)
  let μ := riemannianVolumeMeasure (I := I) (M := M) g₀
  have hTpt := riemannianFiberNormSq_ccTensor02Symm_zero_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ T hδ0 hbound
  have hFpt := hC₀ g₁ T hδ hδ0 htie hbound
  have hpt : ∀ x : M,
      |tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
        (T.toFun x) (U.toFun x)| ≤
      C * δ * riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
        ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) := by
    intro x
    have h := edgePair_point_le (I := I) (M := M) g₀ g₁ T
      hC₀0 hδ0 hTpt hFpt x
    rw [hsymm] at h
    simpa [U, C] using h
  have hcross :=
    DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross
      (I := I) (M := M) T U
  have hsqint :=
    Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g₀ 0 3
        (iteratedCovGrad (I := I) g₀ 0 2 1 T)
  have hrhsint : Integrable
      (fun x => C * δ *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x)) μ :=
    hsqint.const_mul (C * δ)
  unfold Integration.L2.Pairing.tensorL2Inner
  calc
    |∫ x, tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
        (T.toFun x) (U.toFun x) ∂μ|
        ≤ ∫ x, |tensorInnerPointwise (I := I) (M := M) g₀ 0 2 x
          (T.toFun x) (U.toFun x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * δ *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) ∂μ := by
      exact integral_mono hcross.abs hrhsint hpt
    _ = C * δ * ∫ x,
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
          ((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x) ∂μ := by
      rw [integral_const_mul]
    _ = C * δ *
        ‖SmoothCcTensor.toL2
          (iteratedCovGrad (I := I) g₀ 0 2 1 T)‖ ^ 2 := by
      rw [← Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g₀ 0 3
          (iteratedCovGrad (I := I) g₀ 0 2 1 T)]
      change C * δ *
        ‖iteratedCovGrad (I := I) g₀ 0 2 1 T‖ ^ 2 = _
      rw [SmoothCcTensor.norm_toL2]

theorem topOrderDifference_energy_bound
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ}, δ < 1 / 2 → 0 ≤ δ →
        (∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ T y v w) →
        DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ →
        Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T = T →
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2 T.toFun
            (Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricTerm
              (I := I) (M := M) g₀ g₁ T).toFun ≤
          (δ / (1 - δ) + C * δ) *
            ‖SmoothCcTensor.toL2
              (iteratedCovGrad (I := I) g₀ 0 2 1 T)‖ ^ 2 := by
  obtain ⟨C, hC0, hres⟩ := topOrderDifference_remainder_bound (I := I) (M := M) g₀
  refine ⟨C, hC0, ?_⟩
  intro g₁ T δ hδ hδ0 htie hbound hsymm
  have hslot := termPrincipalSlotPairing_le_dirichlet_top (I := I) (M := M) g₀ g₁ 0
    (ccTensorBilinSymm (I := I) g₀ T) htie (by linarith) hδ0 hbound T
  have hibp := deTurckTerm_residual_ibp_zero (I := I) (M := M) g₀ g₁ T
  have hres0 := hres g₁ T hδ hδ0 htie hbound hsymm
  have hinner :
      (⟪iteratedCovGrad (I := I) g₀ 0 2 0 T,
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
            (edgeTermCoeff (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 1 T)⟫_ℝ : ℝ) =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2 T.toFun
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
            (edgeTermCoeff (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 1 T)).toFun := by
    simpa only [iteratedCovGrad_zero] using
      SmoothCcTensor.inner_def (I := I) (M := M)
      (iteratedCovGrad (I := I) g₀ 0 2 0 T)
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
        (edgeTermCoeff (I := I) (M := M) g₀ g₁)
        (iteratedCovGrad (I := I) g₀ 0 2 1 T))
  rw [hinner] at hibp
  have hresle :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2 T.toFun
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2
            (edgeTermCoeff (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 1 T)).toFun ≤
        C * δ *
          ‖SmoothCcTensor.toL2
            (iteratedCovGrad (I := I) g₀ 0 2 1 T)‖ ^ 2 :=
    le_trans (le_abs_self _) hres0
  simp only [oneMinusConnLapSmoothIter_zero] at hibp
  linarith only [hibp, hslot, hresle]

theorem principalDifference_pairing_half_bound
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ}, δ < 1 / 2 → 0 ≤ δ →
        (∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ T y v w) →
        DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ →
        Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T = T →
        δ / (1 - δ) + C * δ ≤ 1 / 2 →
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2 T.toFun
          ((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 T) +
            Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricTerm
              (I := I) (M := M) g₀ g₁ T).toFun ≤
          -(1 / 2 : ℝ) *
            ‖SmoothCcTensor.toL2
              (iteratedCovGrad (I := I) g₀ 0 2 1 T)‖ ^ 2 := by
  obtain ⟨C, hC0, harm⟩ := topOrderDifference_energy_bound (I := I) (M := M) g₀
  refine ⟨C, hC0, ?_⟩
  intro g₁ T δ hδ hδ0 htie hbound hsymm hsmall
  have ha := harm g₁ T hδ hδ0 htie hbound hsymm
  have hgreen :=
    tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs
      (I := I) (M := M) g₀ 0 2 T T
  have hsym := Integration.L2.Pairing.tensorL2Inner_symm (I := I) (M := M) g₀ 0 2
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 T).toFun T.toFun
  have hlap :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2 T.toFun
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 T).toFun =
        -‖SmoothCcTensor.toL2
          (iteratedCovGrad (I := I) g₀ 0 2 1 T)‖ ^ 2 := by
    have hgrad :
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 3
            (covGrad (I := I) (M := M) g₀ 0 2 T).toFun
            (covGrad (I := I) (M := M) g₀ 0 2 T).toFun =
          ‖SmoothCcTensor.toL2
            (covGrad (I := I) (M := M) g₀ 0 2 T)‖ ^ 2 := by
      rw [← DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.inner_def
        (I := I) (M := M)
          (covGrad (I := I) (M := M) g₀ 0 2 T)
          (covGrad (I := I) (M := M) g₀ 0 2 T)]
      rw [real_inner_self_eq_norm_sq, SmoothCcTensor.norm_toL2]
    rw [hgrad, hsym] at hgreen
    have hlap' :
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2 T.toFun
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 T).toFun =
          -‖SmoothCcTensor.toL2
            (covGrad (I := I) (M := M) g₀ 0 2 T)‖ ^ 2 := by
      linarith
    simpa only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero] using hlap'
  have hadd :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2 T.toFun
          ((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 T) +
            Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricTerm
              (I := I) (M := M) g₀ g₁ T).toFun =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2 T.toFun
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 T).toFun +
          Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g₀ 0 2 T.toFun
            (Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricTerm
              (I := I) (M := M) g₀ g₁ T).toFun := by
    rw [SmoothCcTensor.toFun_add]
    exact Integration.L2.Pairing.tensorL2Inner_add_right (I := I) (M := M) g₀ 0 2 T.toFun
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 T).toFun
      (Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricTerm
        (I := I) (M := M) g₀ g₁ T).toFun
      (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross
        (I := I) (M := M) T
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 T))
      (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross
        (I := I) (M := M) T
          (Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricTerm
            (I := I) (M := M) g₀ g₁ T))
  rw [hadd, hlap]
  have hnorm0 : 0 ≤
      ‖SmoothCcTensor.toL2
        (iteratedCovGrad (I := I) g₀ 0 2 1 T)‖ ^ 2 := sq_nonneg _
  linarith only [ha, hadd, hlap, mul_le_mul_of_nonneg_right hsmall hnorm0]

end Spectral
end Analysis
end DifferentialGeometry

end
