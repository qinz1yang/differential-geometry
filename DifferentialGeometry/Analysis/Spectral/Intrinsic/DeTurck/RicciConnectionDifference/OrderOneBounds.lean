module

public import DifferentialGeometry.Analysis.Calculus.EnergyAbsorption
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.QuadraticBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds.SectionComparison

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right tensorInnerPointwise_sq_le_mul)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory DifferentialGeometry.Geometry.TensorField
open scoped BigOperators Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace Real E

private local instance oneTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedAddCommGroup r s

private local instance oneTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedSpace r s

private local instance oneTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleTopology r s

private local instance oneTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleFiber r s

private local instance oneTensorRSNormedAddCommGroupOfRiemannianBundle
    (r s : ℕ) [Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y)] (x : M) :
    NormedAddCommGroup (TensorRSSpace r s I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TensorRSSpace r s I y) x

private def oneOut0312 : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

private def oneOut0213 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩

private def oneOut2301 : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

private def oneOut1302 : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

private def oneOut1203 : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

private def oneIn102 : Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

private def oneIn120 : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

private def oneTerm0 (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 3 4 :=
  DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
      (permCoeff (I := I) (M := M) g oneOut0312)
      (connectionDifferenceContravariantInsertionField (I := I) g gm)) oneIn102

private def oneTerm1 (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 3 4 :=
  DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
      (permCoeff (I := I) (M := M) g oneOut0213)
      (connectionDifferenceContravariantInsertionField (I := I) g gm)) oneIn120

private def oneTerm2 (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 3 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
    (permCoeff (I := I) (M := M) g oneOut2301)
    (connectionDifferenceContravariantInsertionField (I := I) g gm)

private def oneTerm3 (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 3 4 :=
  DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
      (permCoeff (I := I) (M := M) g oneOut1302)
      (connectionDifferenceContravariantInsertionField (I := I) g gm)) oneIn102

private def oneTerm4 (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 3 4 :=
  DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
      (permCoeff (I := I) (M := M) g oneOut1203)
      (connectionDifferenceContravariantInsertionField (I := I) g gm)) oneIn120

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem oneKer_split
    (g gm : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gm =
      -(oneTerm0 (I := I) (M := M) g gm +
        oneTerm1 (I := I) (M := M) g gm +
        oneTerm2 (I := I) (M := M) g gm +
        oneTerm3 (I := I) (M := M) g gm +
        oneTerm4 (I := I) (M := M) g gm) := rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem oneTerm_riemannianFiberNormSq
    (g gm : SmoothRiemannianMetric I M)
    (sigma : Equiv.Perm (Fin 4)) (q : Nat) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
            (permCoeff (I := I) (M := M) g sigma)
            (connectionDifferenceContravariantInsertionField (I := I) g gm))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g gm)).toSection x) := by
  refine riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
    (I := I) (M := M) g 3 4 sigma
    (connectionDifferenceContravariantInsertionField (I := I) g gm)
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
      (permCoeff (I := I) (M := M) g sigma)
      (connectionDifferenceContravariantInsertionField (I := I) g gm))
    (fun y d => ?_) q x
  have hy :
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y →L[Real]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I y from
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
          (permCoeff (I := I) (M := M) g sigma)
          (connectionDifferenceContravariantInsertionField (I := I) g gm)).toSection y) d =
        Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) sigma y
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y →L[Real]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I y from
            (connectionDifferenceContravariantInsertionField (I := I) g gm).toSection y) d) := rfl
  rw [hy, Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem reindexedOneTerm_riemannianFiberNormSq
    (g gm : SmoothRiemannianMetric I M)
    (sigma : Equiv.Perm (Fin 4)) (rho : Equiv.Perm (Fin 3))
    (q : Nat) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
          (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 4
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
              (permCoeff (I := I) (M := M) g sigma)
              (connectionDifferenceContravariantInsertionField (I := I) g gm)) rho)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g gm)).toSection x) := by
  rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
    (I := I) (M := M) g 3 4
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
      (permCoeff (I := I) (M := M) g sigma)
      (connectionDifferenceContravariantInsertionField (I := I) g gm)) rho q x]
  exact oneTerm_riemannianFiberNormSq (I := I) (M := M) g gm sigma q x

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem linearizedRicciConnectionDifferenceOrderOneKernel_fiberNormSq_le
    (g gm : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 3 4 x
        ((linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gm).toSection x) ≤
      46 * riemannianFiberNormSq (I := I) (M := M) g 3 4 x
        ((connectionDifferenceContravariantInsertionField (I := I) g gm).toSection x) := by
  let Q : Real := riemannianFiberNormSq (I := I) (M := M) g 3 4 x
    ((connectionDifferenceContravariantInsertionField (I := I) g gm).toSection x)
  let A0 := (oneTerm0 (I := I) (M := M) g gm).toSection x
  let A1 := (oneTerm1 (I := I) (M := M) g gm).toSection x
  let A2 := (oneTerm2 (I := I) (M := M) g gm).toSection x
  let A3 := (oneTerm3 (I := I) (M := M) g gm).toSection x
  let A4 := (oneTerm4 (I := I) (M := M) g gm).toSection x
  have h0 : riemannianFiberNormSq (I := I) (M := M) g 3 4 x A0 = Q := by
    simpa only [A0, oneTerm0, Q, CovariantGradient.iteratedCovGrad_zero, Nat.add_zero] using
      reindexedOneTerm_riemannianFiberNormSq (I := I) (M := M) g gm oneOut0312 oneIn102 0 x
  have h1 : riemannianFiberNormSq (I := I) (M := M) g 3 4 x A1 = Q := by
    simpa only [A1, oneTerm1, Q, CovariantGradient.iteratedCovGrad_zero, Nat.add_zero] using
      reindexedOneTerm_riemannianFiberNormSq (I := I) (M := M) g gm oneOut0213 oneIn120 0 x
  have h2 : riemannianFiberNormSq (I := I) (M := M) g 3 4 x A2 = Q := by
    simpa only [A2, oneTerm2, Q, CovariantGradient.iteratedCovGrad_zero, Nat.add_zero] using
      oneTerm_riemannianFiberNormSq (I := I) (M := M) g gm oneOut2301 0 x
  have h3 : riemannianFiberNormSq (I := I) (M := M) g 3 4 x A3 = Q := by
    simpa only [A3, oneTerm3, Q, CovariantGradient.iteratedCovGrad_zero, Nat.add_zero] using
      reindexedOneTerm_riemannianFiberNormSq (I := I) (M := M) g gm oneOut1302 oneIn102 0 x
  have h4 : riemannianFiberNormSq (I := I) (M := M) g 3 4 x A4 = Q := by
    simpa only [A4, oneTerm4, Q, CovariantGradient.iteratedCovGrad_zero, Nat.add_zero] using
      reindexedOneTerm_riemannianFiberNormSq (I := I) (M := M) g gm oneOut1203 oneIn120 0 x
  have h01 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 3 4 x A0 A1
  have h012 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 3 4 x (A0 + A1) A2
  have h0123 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 3 4 x (A0 + A1 + A2) A3
  have h01234 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 3 4 x (A0 + A1 + A2 + A3) A4
  have hsum : riemannianFiberNormSq (I := I) (M := M) g 3 4 x
      (A0 + A1 + A2 + A3 + A4) ≤ 46 * Q := by
    have h01' : riemannianFiberNormSq (I := I) (M := M) g 3 4 x
        (A0 + A1) ≤ 4 * Q := by linarith only [h01, h0, h1]
    have h012' : riemannianFiberNormSq (I := I) (M := M) g 3 4 x
        (A0 + A1 + A2) ≤ 10 * Q := by linarith only [h012, h01', h2]
    have h0123' : riemannianFiberNormSq (I := I) (M := M) g 3 4 x
        (A0 + A1 + A2 + A3) ≤ 22 * Q := by linarith only [h0123, h012', h3]
    linarith only [h01234, h0123', h4]
  rw [oneKer_split (I := I) (M := M) g gm,
    SmoothCcTensor.toSection_neg]
  change riemannianFiberNormSq (I := I) (M := M) g 3 4 x
      (-(A0 + A1 + A2 + A3 + A4)) ≤ 46 * Q
  rw [riemannianFiberNormSq_neg_fib (I := I) (M := M) g 3 4 x]
  exact hsum

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [I.Boundaryless] in
theorem linearizedRicciConnectionDifferenceOrderOneCoefficient_fiberNormSq_le (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
        (_htie : ∀ (y : M) (u v : TangentSpace I y),
          gm.inner y u v = g.inner y u v +
            ccTensorBilinSymm (I := I) g P y u v)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) delta →
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 3 2 x
              ((Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
                (I := I) (M := M) g gm).toSection x) ≤
            C ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
              ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection x) := by
  classical
  obtain ⟨Ct, hCt0, htrace⟩ :=
    RicciDeTurck.ConnectionDifference.OrderZero.ricciCometricFourTraceCoefficient_fiberNormSq_jet_le_antidiagonalTupleGridSum
      (I := I) (M := M) g (show (1 / 2 : Real) < 1 by norm_num)
  obtain ⟨Ca, hCa0, hconn⟩ :=
    Tensor.CovGrad.ConnectionDifference.FibreBounds.connectionDifferenceSection_riemannianFiberNormSq_le_iteratedCovGrad_of_lt_one
      (I := I) (M := M) g (δ₀ := 1 / 2)
        (show (1 / 2 : Real) < 1 by norm_num)
  let d : Real := Module.finrank Real E
  let K : Real := Ct 0 * (46 * d ^ 2 * Ca ^ 2)
  have hK0 : 0 ≤ K := by
    dsimp only [K, d]
    exact mul_nonneg (hCt0 0)
      (mul_nonneg (mul_nonneg (show (0 : Real) ≤ 46 by norm_num) (sq_nonneg _))
        (sq_nonneg _))
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro gm P htie delta hdelta hdelta0 hPbound x
  let instTens : Bundle.RiemannianBundle
      (fun y : M => TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g 0 3
  let P1 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection x)
  let Ac : Real := riemannianFiberNormSq (I := I) (M := M) g 1 2 x
    ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x)
  let Ai : Real := riemannianFiberNormSq (I := I) (M := M) g 3 4 x
    ((connectionDifferenceContravariantInsertionField (I := I) g gm).toSection x)
  let Kr : Real := riemannianFiberNormSq (I := I) (M := M) g 3 4 x
    ((linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gm).toSection x)
  let Tr : Real := riemannianFiberNormSq (I := I) (M := M) g 4 2 x
    ((ricciCometricFourTraceCoefficient (I := I) g gm).toSection x)
  have hAc : Ac ≤ Ca ^ 2 * P1 := by
    have hraw := hconn gm P hdelta hdelta0 htie hPbound x
    calc
      Ac ≤ Ca ^ 2 *
          ‖((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection x :
            TensorRSSpace 0 3 I x)‖ ^ 2 := by
        simpa only [Ac] using hraw
      _ = Ca ^ 2 * P1 := by
        have hn := riemannianFiberNormSq_eq_bundle_norm_sq
          (I := I) (M := M) g 0 3 x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection x)
        exact congrArg (fun z : Real => Ca ^ 2 * z) hn.symm
  have hAi : Ai ≤ d ^ 2 * Ac := by
    simpa only [Ai, Ac, d] using
      riemannianFiberNormSq_connectionDifferenceContravariantInsertionField_le (I := I) (M := M) g gm x
  have hKr : Kr ≤ 46 * Ai := by
    simpa only [Kr, Ai] using linearizedRicciConnectionDifferenceOrderOneKernel_fiberNormSq_le (I := I) (M := M) g gm x
  have hTr : Tr ≤ Ct 0 := by
    have hraw := htrace gm P htie hdelta hdelta0 hPbound 0 x
    simpa only [Tr, CovariantGradient.iteratedCovGrad_zero, Nat.zero_add, Nat.add_zero,
      Finset.sum_range_one, Combinatorics.compositionGrid_zero,
      mul_one] using hraw
  have hTr0 : 0 ≤ Tr :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 2 x _
  have hcomp := OperatorField.riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g 3 4 2 x
    ((ricciCometricFourTraceCoefficient (I := I) g gm).toSection x)
    ((linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gm).toSection x)
  rw [linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp,
    OperatorField.operatorFieldComposition_toSection]
  calc
    _ ≤ Tr * Kr := by simpa only [Tr, Kr] using hcomp
    _ ≤ Tr * (46 * Ai) :=
      mul_le_mul_of_nonneg_left hKr hTr0
    _ ≤ Tr * (46 * (d ^ 2 * Ac)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hAi (by norm_num)) hTr0
    _ ≤ (Ct 0) * (46 * (d ^ 2 * Ac)) := by
      exact mul_le_mul_of_nonneg_right hTr
        (mul_nonneg (by norm_num)
          (mul_nonneg (sq_nonneg d)
            (riemannianFiberNormSq_nonneg (I := I) (M := M) g 1 2 x _)))
    _ ≤ (Ct 0) * (46 * (d ^ 2 * (Ca ^ 2 * P1))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hAc (sq_nonneg d)) (by norm_num))
        (hCt0 0)
    _ = K * P1 := by
      simp only [K]
      ring
    _ = (Real.sqrt K) ^ 2 * P1 := by rw [Real.sq_sqrt hK0]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private theorem onePair_point
    (g : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 2) (F : SmoothCcTensor g 3 2)
    {C delta : Real} (hC0 : 0 ≤ C) (hdelta0 : 0 ≤ delta)
    (hW : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (W.toSection x) ≤
        (Module.finrank Real E : Real) ^ 2 * delta ^ 2)
    (hF : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 3 2 x
          (F.toSection x) ≤
        C ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W).toSection x))
    (x : M) :
    |tensorInnerPointwise (I := I) (M := M) g 0 2 x
        (W.toFun x)
        ((OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 F
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W)).toFun x)| ≤
      (Module.finrank Real E : Real) * C * delta *
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W).toSection x) := by
  classical
  let S := W.toSection x
  let D := (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W).toSection x
  let U := (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 F
    (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W)).toSection x
  let d : Real := Module.finrank Real E
  let q : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x D
  have hq0 : 0 ≤ q := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 3 x D
  have hS0 : riemannianFiberNormSq (I := I) (M := M) g 0 2 x S ≤
      d ^ 2 * delta ^ 2 := by simpa only [S, d] using hW x
  have hU0 : riemannianFiberNormSq (I := I) (M := M) g 0 2 x U ≤
      C ^ 2 * q ^ 2 := by
    have happ : riemannianFiberNormSq (I := I) (M := M) g 0 2 x U ≤
        riemannianFiberNormSq (I := I) (M := M) g 3 2 x
            (F.toSection x) * q := by
      dsimp only [U, q, D]
      rw [OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
      exact FunctionalAnalysis.TensorField.riemannianFiberNormSq_comp_le_mul
        (I := I) (M := M) g 3 2 x _ _
    calc
      _ ≤ riemannianFiberNormSq (I := I) (M := M) g 3 2 x
          (F.toSection x) * q := happ
      _ ≤ (C ^ 2 * q) * q :=
        mul_le_mul_of_nonneg_right (by simpa only [q, D] using hF x) hq0
      _ = C ^ 2 * q ^ 2 := by ring
  have hcs := tensorInnerPointwise_sq_le_mul
    (I := I) (M := M) g 0 2 x
      (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)
  have hcs' :
      (tensorInnerPointwise (I := I) (M := M) g 0 2 x
        (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)) ^ 2 ≤
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x S *
            riemannianFiberNormSq (I := I) (M := M) g 0 2 x U := by
    simpa only [riemannianFiberNormSq_eq_tensorInnerPointwise] using hcs
  have hprod :
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x S *
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x U ≤
        (d * C * delta * q) ^ 2 := by
    calc
      _ ≤ (d ^ 2 * delta ^ 2) * (C ^ 2 * q ^ 2) :=
        mul_le_mul hS0 hU0
          (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 2 x U)
          (mul_nonneg (sq_nonneg d) (sq_nonneg delta))
      _ = (d * C * delta * q) ^ 2 := by ring
  have hsq := hcs'.trans hprod
  have hrhs0 : 0 ≤ d * C * delta * q :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (Module.finrank Real E)) hC0) hdelta0)
      hq0
  change |tensorInnerPointwise (I := I) (M := M) g 0 2 x
      (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)| ≤
    d * C * delta * q
  have hsqabs : |tensorInnerPointwise (I := I) (M := M) g 0 2 x
      (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)| ^ 2 ≤
      (d * C * delta * q) ^ 2 := by
    simpa only [sq_abs] using hsq
  have hle : |tensorInnerPointwise (I := I) (M := M) g 0 2 x
      (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)| ≤
      |d * C * delta * q| := by
    simpa only [abs_abs] using sq_le_sq.mp hsqabs
  simpa only [abs_of_nonneg hrhs0] using hle

omit [I.Boundaryless] in
theorem linearizedRicciConnectionDifferenceOrderOne_path_pairing_le (g : SmoothRiemannianMetric I M) :
    ∃ delta0 : Real, 0 < delta0 ∧ delta0 < 1 / 2 ∧
      ∀ (W : SmoothCcTensor g 0 2)
        (_hWsymm : ∀ (x : M) (u v : TangentSpace I x),
          Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g W x u v =
            Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g W x v u)
        {delta s : Real}, 0 ≤ delta → delta ≤ delta0 →
        (hWbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g W) delta) →
        s ∈ Set.Icc (0 : Real) 1 →
        (-2 : Real) * Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2
              (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
                (I := I) (M := M) g
                (metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s))
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W)).toFun ≤
          (1 / 8 : Real) *
            ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 := by
  classical
  obtain ⟨C0, hC00, hcoeff⟩ := linearizedRicciConnectionDifferenceOrderOneCoefficient_fiberNormSq_le (I := I) (M := M) g
  let d : Real := Module.finrank Real E
  let C : Real := d * C0
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg (Module.finrank Real E)) hC00
  obtain ⟨delta0, hdelta0, hdelta0half, habsorb⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_absorptive_energy_estimate_of_green_identity
      (V := SmoothCcTensor g 0 2) (Y := ℝ)
      (c0 := 0) (c1 := C) (c2 := 1) (by norm_num) hC (by norm_num)
  refine ⟨delta0, hdelta0, hdelta0half, ?_⟩
  intro W hWsymm delta s hdelta0' hdeltaCap hWbound hs
  let P : SmoothCcTensor g 0 2 := s • W
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s
  let D : SmoothCcTensor g 0 3 :=
    CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W
  let F : SmoothCcTensor g 3 2 :=
    Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g gm
  let U : SmoothCcTensor g 0 2 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 F D
  let mu := riemannianVolumeMeasure (I := I) (M := M) g
  have hdeltaHalf : delta ≤ 1 / 2 :=
    hdeltaCap.trans hdelta0half.le
  have hdeltaLt : delta < 1 :=
    lt_of_le_of_lt hdeltaHalf (by norm_num)
  have hsSmall : s ∈ metricPerturbationPathDomain (δ := delta) (δ' := 0) :=
    Icc_subset_metricPerturbationPathDomain hdeltaLt (by norm_num) hs
  have htie : ∀ (y : M) (u v : TangentSpace I y),
      gm.inner y u v = g.inner y u v +
        ccTensorBilinSymm (I := I) g P y u v := by
    intro y u v
    have hpath := metricPerturbationPath_inner_of_mem (I := I) (M := M)
      g W 0 hWbound (Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g)
      hsSmall y u v
    simpa only [gm, metricPerturbationPathFromZero, P, convexPerturbation, smul_zero,
      zero_add] using hpath
  have hsabs : |s| ≤ 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ 1 := by
    calc
      s ^ 2 = s * s := pow_two s
      _ ≤ 1 * 1 := mul_le_mul hs.2 hs.2 hs.1 zero_le_one
      _ = 1 := one_mul 1
  have hPraw := Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_smul
    (I := I) (M := M) g s W hWbound
  have hrad : |s| * delta ≤ delta := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hsabs hdelta0'
  have hPbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) delta :=
    metricCauchySchwarzBound_ccTensorBilinSymm_mono (I := I) (M := M) g P hrad
      hPraw
  have hgrad : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection y) ≤
        riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          (D.toSection y) := by
    intro y
    rw [show CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P = s • D from by
      simp only [P, D, iteratedCovGrad_smul]]
    rw [SmoothCcTensor.toSection_smul]
    change riemannianFiberNormSq (I := I) (M := M) g 0 3 y
        (s • D.toSection y) ≤ _
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul]
    exact mul_le_of_le_one_left
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 3 y _) hs2
  have hFraw := hcoeff gm P htie hdeltaHalf hdelta0' hPbound
  have hF : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 3 2 x
          (F.toSection x) ≤
        C0 ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          (D.toSection x) := by
    intro x
    calc
      _ ≤ C0 ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection x) := hFraw x
      _ ≤ C0 ^ 2 * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          (D.toSection x) := mul_le_mul_of_nonneg_left (hgrad x) (sq_nonneg C0)
  have hWfix : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W = W :=
    ccTensor02Symm_eq_self (I := I) (M := M) g W hWsymm
  have hWpt := riemannianFiberNormSq_ccTensor02Symm_zero_le_deTurckLieConnectionDifferenceDerivative
    (I := I) (M := M) g W hdelta0' hWbound
  rw [hWfix] at hWpt
  have hpt : ∀ x : M,
      |tensorInnerPointwise (I := I) (M := M) g 0 2 x
        (W.toFun x) (U.toFun x)| ≤
      C * delta * riemannianFiberNormSq (I := I) (M := M) g 0 3 x
        (D.toSection x) := by
    intro x
    exact onePair_point (I := I) (M := M) g W F hC00 hdelta0'
      hWpt hF x
  have hcross :=
    DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross
      (I := I) (M := M) W U
  have hsqint := Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
    (I := I) (M := M) g 0 3 D
  have hrhsint : Integrable
      (fun x => C * delta *
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          (D.toSection x)) mu := hsqint.const_mul (C * delta)
  have habs :
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 W.toFun U.toFun| ≤
        C * delta * ‖D‖ ^ 2 := by
    unfold Integration.L2.Pairing.tensorL2Inner
    calc
      |∫ x, tensorInnerPointwise (I := I) (M := M) g 0 2 x
          (W.toFun x) (U.toFun x) ∂mu| ≤
        ∫ x, |tensorInnerPointwise (I := I) (M := M) g 0 2 x
          (W.toFun x) (U.toFun x)| ∂mu := abs_integral_le_integral_abs
      _ ≤ ∫ x, C * delta *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) ∂mu := integral_mono hcross.abs hrhsint hpt
      _ = C * delta * ∫ x,
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) ∂mu := by rw [integral_const_mul]
      _ = C * delta * ‖D‖ ^ 2 := by
        have hnorm :=
          Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
            (I := I) (M := M) g 0 3 D
        exact congrArg (fun z : Real => C * delta * z) hnorm.symm
  have hCdelta : 0 ≤ C * delta := mul_nonneg hC hdelta0'
  have hpair : -2 * inner ℝ W U ≤
      2 * ‖C * delta * ‖D‖‖ * ‖‖D‖‖ := by
    rw [SmoothCcTensor.inner_def]
    calc
      (-2 : Real) * Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 W.toFun U.toFun =
          2 * (-Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 W.toFun U.toFun) := by
        rw [neg_mul, mul_neg]
      _ ≤ 2 * |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 W.toFun U.toFun| :=
        mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
      _ ≤ 2 * (C * delta * ‖D‖ ^ 2) :=
        mul_le_mul_of_nonneg_left habs (by norm_num)
      _ = 2 * (C * delta * ‖D‖) * ‖D‖ := by ring
      _ = 2 * ‖C * delta * ‖D‖‖ * ‖‖D‖‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hCdelta (norm_nonneg D)),
          abs_of_nonneg (norm_nonneg D)]
  have hA : ‖C * delta * ‖D‖‖ ≤ 0 * delta * ‖W‖ + C * delta * ‖‖D‖‖ := by
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hCdelta (norm_nonneg D)),
      abs_of_nonneg (norm_nonneg D), zero_mul, zero_add]
    exact le_rfl
  have hB : ‖‖D‖‖ ≤ 1 * ‖‖D‖‖ := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg D), one_mul]
    exact le_rfl
  have hgen := habsorb delta (fun _ => U)
    (fun _ => C * delta * ‖D‖) (fun _ => ‖D‖) (fun _ => ‖D‖) W
    hdelta0' hdeltaCap hpair hA hB
  have hzero : (16 : Real) * (0 * 1) ^ 2 = 0 := by norm_num
  rw [hzero] at hgen
  simp only [zero_mul, add_zero] at hgen
  simpa only [U, D, SmoothCcTensor.inner_def, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg D)] using hgen

end Spectral
end Analysis
end DifferentialGeometry

end
