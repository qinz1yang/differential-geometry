module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.Pairing
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg
    riemannianFiberNormSq_add_le riemannianFiberNormSq_sub_le)

noncomputable section
open Bundle Manifold Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Operator.Tensor
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def koszulOp
    (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  (1 / 2 : ℝ) •
    (permCoeff (I := I) (M := M) g (Equiv.swap (0 : Fin 3) 2) +
      permCoeff (I := I) (M := M) g (finRotate 3) -
      permCoeff (I := I) (M := M) g (Equiv.swap (1 : Fin 3) 2))

def connectionDifferenceLowOrderOperator
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3
    (permCoeff (I := I) (M := M) g RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation)
    (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2
        (metricComparisonEndomorphismField (I := I) (M := M) g gm))
      (koszulOp (I := I) (M := M) g))

def ricciConnectionDifferenceDerivativeCyclicPermutation : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩

noncomputable def ricciConnectionPrincipalCoefficient
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 4 4 :=
  DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 4
    (permCoeff (I := I) (M := M) g ricciConnectionDifferenceDerivativeCyclicPermutation)
    (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 3
      (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldComposition_permutation_eq_reindexCoefficient
    (g : SmoothRiemannianMetric I M) {d : ℕ}
    (Φ : SmoothCcTensor g d d) (ρ : Equiv.Perm (Fin d)) :
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g d d d Φ
        (permCoeff (I := I) (M := M) g ρ) =
      reindexCoefficientInputSlots (I := I) (M := M) g d d Φ ρ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rw [DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply,
    reindexCoefficientInputSlots_toSection, reindexCoefficientInputSlotsFiber_apply]
  change (show Tensor0SSpace d I x →L[ℝ] Tensor0SSpace d I x from
      Φ.toSection x) (Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) ρ x D) = _
  rw [Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM_apply]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem riemannianFiberNormSq_permutation_left
    (g : SmoothRiemannianMetric I M) {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) (S : SmoothCcTensor g d d) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g d d x
        ((DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g d d d
          (permCoeff (I := I) (M := M) g ρ) S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g d d x
        (S.toSection x) := by
  have h := DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
    (I := I) (M := M) g d d ρ S
    (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g d d d
      (permCoeff (I := I) (M := M) g ρ) S)
    (fun y D => by
      rw [DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply]
      change Tensor0SSpace.toModel
          (Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) ρ y
            ((show Tensor0SSpace d I y →L[ℝ] Tensor0SSpace d I y from
              S.toSection y) D)) = _
      rw [Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM_apply, Tensor0SSpace.toModel_ofModel]) 0 x
  simpa only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, Nat.add_zero] using h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem connectionDifferenceLowOrderOperator_decomposition
    (g gm : SmoothRiemannianMetric I M) :
    connectionDifferenceLowOrderOperator (I := I) (M := M) g gm =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3
        (permCoeff (I := I) (M := M) g RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation)
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2
            (metricComparisonEndomorphismField (I := I) (M := M) g gm))
          ((1 / 2 : ℝ) •
            (permCoeff (I := I) (M := M) g (Equiv.swap (0 : Fin 3) 2) +
              permCoeff (I := I) (M := M) g (finRotate 3) -
              permCoeff (I := I) (M := M) g
                (Equiv.swap (1 : Fin 3) 2)))) := rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem ricciConnectionPrincipalCoefficient_fiberNormSq_le
    (g gm : SmoothRiemannianMetric I M) {P : SmoothCcTensor g 0 2} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 3)
    (hP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ)
    (htie : ∀ (x : M) (v w : TangentSpace I x),
      gm.inner x v w = g.inner x v w + ccTensorBilinSymm (I := I) g P x v w)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 4 x
        ((ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection x) ≤
      (27 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) ^ 5 := by
  classical
  let n : ℝ := Module.finrank ℝ E
  let F : ℝ := n ^ 2 * (n ^ 2 * (1 / (1 - (1 / 3 : ℝ))) ^ 2)
  have hsharp := Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_sharpFlatEndoCc_le_of_lt_one
    (I := I) (M := M) g (δ₀ := (1 : ℝ) / 3)
    (by norm_num) gm P htie (δ := δ) hδ hδ0 hP x
  have hslot := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
    (I := I) (M := M) g 2
    (metricComparisonEndomorphismField (I := I) (M := M) g gm) 0 x
  simp only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, Nat.add_zero, Nat.reduceAdd] at hslot
  have hbase :
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g gm) =
        Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gm :=
    (sharpFlatEndoCc_eq_slotInsert_fullRaised
      (I := I) (M := M) g gm).symm
  rw [hbase] at hslot
  have hE :
      riemannianFiberNormSq (I := I) (M := M) g 3 3 x
          ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2
            (metricComparisonEndomorphismField (I := I) (M := M) g gm)).toSection x) ≤ F := by
    refine hslot.trans ?_
    dsimp only [F, n]
    exact mul_le_mul_of_nonneg_left hsharp (sq_nonneg _)
  let E1 : SmoothCcTensor g 3 3 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2
      (metricComparisonEndomorphismField (I := I) (M := M) g gm)
  let Z : SmoothCcTensor g 3 3 :=
    (1 / 2 : ℝ) •
      (permCoeff (I := I) (M := M) g (Equiv.swap (0 : Fin 3) 2) +
        permCoeff (I := I) (M := M) g (finRotate 3) -
        permCoeff (I := I) (M := M) g (Equiv.swap (1 : Fin 3) 2))
  let Y : SmoothCcTensor g 3 3 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 E1 Z
  have hYsplit : Y = (1 / 2 : ℝ) •
      (reindexCoefficientInputSlots (I := I) (M := M) g 3 3 E1
          (Equiv.swap (0 : Fin 3) 2) +
        reindexCoefficientInputSlots (I := I) (M := M) g 3 3 E1 (finRotate 3) -
        reindexCoefficientInputSlots (I := I) (M := M) g 3 3 E1
          (Equiv.swap (1 : Fin 3) 2)) := by
    dsimp only [Y, Z]
    let A : SmoothCcTensor g 3 3 :=
      permCoeff (I := I) (M := M) g (Equiv.swap (0 : Fin 3) 2)
    let Bp : SmoothCcTensor g 3 3 :=
      permCoeff (I := I) (M := M) g (finRotate 3)
    let C : SmoothCcTensor g 3 3 :=
      permCoeff (I := I) (M := M) g (Equiv.swap (1 : Fin 3) 2)
    have hinner :
        DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 E1 (A + Bp - C) =
          reindexCoefficientInputSlots (I := I) (M := M) g 3 3 E1
              (Equiv.swap (0 : Fin 3) 2) +
            reindexCoefficientInputSlots (I := I) (M := M) g 3 3 E1 (finRotate 3) -
            reindexCoefficientInputSlots (I := I) (M := M) g 3 3 E1
              (Equiv.swap (1 : Fin 3) 2) := by
      calc
        DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 E1 (A + Bp - C) =
            DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 E1 (A + Bp) -
              DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 E1 C :=
          DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right (I := I) (M := M) g 3 3 3 E1 (A + Bp) C
        _ = (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 E1 A +
              DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 E1 Bp) -
              DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 E1 C := by
          exact congrArg
            (fun X => X - DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 E1 C)
            (DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_add_right (I := I) (M := M) g 3 3 3 E1 A Bp)
        _ = _ := by
          dsimp only [A, Bp, C]
          rw [operatorFieldComposition_permutation_eq_reindexCoefficient, operatorFieldComposition_permutation_eq_reindexCoefficient, operatorFieldComposition_permutation_eq_reindexCoefficient]
    calc
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 E1
          ((1 / 2 : ℝ) • (A + Bp - C)) =
        (1 / 2 : ℝ) • DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 E1
          (A + Bp - C) :=
        DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_smul_right (I := I) (M := M) g 3 3 3
          (1 / 2 : ℝ) E1 (A + Bp - C)
      _ = _ := congrArg ((1 / 2 : ℝ) • ·) hinner
  let q : ℝ := riemannianFiberNormSq (I := I) (M := M) g 3 3 x
    (E1.toSection x)
  have hq0 : 0 ≤ q := riemannianFiberNormSq_nonneg _ _ _ _ _
  have hre : ∀ ρ : Equiv.Perm (Fin 3),
      riemannianFiberNormSq (I := I) (M := M) g 3 3 x
          ((reindexCoefficientInputSlots (I := I) (M := M) g 3 3 E1 ρ).toSection x) = q := by
    intro ρ
    have h := DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g 3 3 E1 ρ 0 x
    simpa only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, Nat.add_zero, q] using h
  have hYq : riemannianFiberNormSq (I := I) (M := M) g 3 3 x
      (Y.toSection x) ≤ 3 * q := by
    let A := reindexCoefficientInputSlots (I := I) (M := M) g 3 3 E1
      (Equiv.swap (0 : Fin 3) 2)
    let B := reindexCoefficientInputSlots (I := I) (M := M) g 3 3 E1 (finRotate 3)
    let C := reindexCoefficientInputSlots (I := I) (M := M) g 3 3 E1
      (Equiv.swap (1 : Fin 3) 2)
    rw [hYsplit, SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul,
      Pi.smul_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul]
    rw [show ((A + B - C).toSection x) =
        (A.toSection x + B.toSection x) - C.toSection x from by
      rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add]
      rfl]
    have hsub := riemannianFiberNormSq_sub_le
      (I := I) (M := M) g 3 3 x
      (A.toSection x + B.toSection x) (C.toSection x)
    have hadd := riemannianFiberNormSq_add_le
      (I := I) (M := M) g 3 3 x (A.toSection x) (B.toSection x)
    have hA := hre (Equiv.swap (0 : Fin 3) 2)
    have hB := hre (finRotate 3)
    have hC := hre (Equiv.swap (1 : Fin 3) 2)
    change riemannianFiberNormSq (I := I) (M := M) g 3 3 x
        (A.toSection x) = q at hA
    change riemannianFiberNormSq (I := I) (M := M) g 3 3 x
        (B.toSection x) = q at hB
    change riemannianFiberNormSq (I := I) (M := M) g 3 3 x
        (C.toSection x) = q at hC
    rw [hC] at hsub
    rw [hA, hB] at hadd
    nlinarith
  have hconn_id : connectionDifferenceLowOrderOperator (I := I) (M := M) g gm =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3
        (permCoeff (I := I) (M := M) g RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation) Y := by
    rw [connectionDifferenceLowOrderOperator_decomposition]
  have hconn : riemannianFiberNormSq (I := I) (M := M) g 3 3 x
      ((connectionDifferenceLowOrderOperator (I := I) (M := M) g gm).toSection x) ≤ 3 * F := by
    rw [hconn_id, riemannianFiberNormSq_permutation_left]
    exact hYq.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  calc
    riemannianFiberNormSq (I := I) (M := M) g 4 4 x
        ((ricciConnectionPrincipalCoefficient (I := I) (M := M) g gm).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 4 4 x
        ((DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 3
          (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)).toSection x) := by
          rw [ricciConnectionPrincipalCoefficient, riemannianFiberNormSq_permutation_left]
    _ = n * riemannianFiberNormSq (I := I) (M := M) g 3 3 x
        ((connectionDifferenceLowOrderOperator (I := I) (M := M) g gm).toSection x) := by
          simpa only [n] using riemannianFiberNormSq_slotExtend_eq
            (I := I) (M := M) g 3 3
            (connectionDifferenceLowOrderOperator (I := I) (M := M) g gm) x
    _ ≤ n * (3 * F) := mul_le_mul_of_nonneg_left hconn (by positivity)
    _ = (27 / 4 : ℝ) * (Module.finrank ℝ E : ℝ) ^ 5 := by
      dsimp only [F, n]
      norm_num
      ring

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference

end
