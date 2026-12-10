module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferenceBounds
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.SecondOrderTraceCoefficient
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
private theorem slots_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (Ψ : SmoothCcTensor g 1 2) :
    covariantJetNormSq (I := I) (M := M) g 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 Ψ)) ≤
      9 * covariantJetNormSq (I := I) (M := M) g 2 Ψ := by
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 Ψ)) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 Ψ) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g 2 3 (m := 2) _
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          covariantJetNormSq (I := I) (M := M) g 2 Ψ) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 2 (m := 2) Ψ)
        (Nat.cast_nonneg _)
    _ = 9 * covariantJetNormSq (I := I) (M := M) g 2 Ψ := by
      rw [hDim]
      ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem liePiece_sub
    (g gT gU : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    (ΨT ΨU : SmoothCcTensor g 1 2) :
    lieFirstOrderPiece (I := I) (M := M) g gT σ ρ ΨT -
        lieFirstOrderPiece (I := I) (M := M) g gU σ ρ ΨU =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 3 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 2
            (deTurckLieTraceCoeff (I := I) (M := M) g gU σ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 (ΨT - ΨU))) +
          DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 2
            (deTurckLieTraceCoeff (I := I) (M := M) g gT σ -
              deTurckLieTraceCoeff (I := I) (M := M) g gU σ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 ΨT))) ρ := by
  simp only [lieFirstOrderPiece]
  unfold deTurckLieTraceCoeffPiece
  rw [← reindexCoefficientInputSlots_sub (I := I) (M := M) g,
    DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.slotExtend_sub, DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.slotExtend_sub,
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right, DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_sub_left]
  congr 1
  module

theorem exists_deTurckLieTracePiece_pairing_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
        (ΨT ΨU : SmoothCcTensor g 1 2)
        (Tb Td Qt Qd : ℝ),
        0 ≤ Tb → 0 ≤ Td → 0 ≤ Qt → 0 ≤ Qd →
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieTraceCoeff (I := I) (M := M) g gU σ) ≤
          Tb ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (deTurckLieTraceCoeff (I := I) (M := M) g gT σ -
              deTurckLieTraceCoeff (I := I) (M := M) g gU σ) ≤
          Td ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 ΨT ≤ Qt ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (ΨT - ΨU) ≤ Qd ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (lieFirstOrderPiece (I := I) (M := M) g gT σ ρ ΨT -
            lieFirstOrderPiece (I := I) (M := M) g gU σ ρ ΨU) ≤
        (C * (Tb * Qd + Td * Qt)) ^ 2 := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 4 2
  let H : ℝ := Real.sqrt Ca
  let C : ℝ := 6 * H
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hHsq : H ^ 2 = Ca := by
    simpa only [H] using Real.sq_sqrt hCa
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hH
  refine ⟨C, hC, ?_⟩
  intro gT gU σ ρ ΨT ΨU Tb Td Qt Qd
    hTb hTd hQt hQd hTb2 hTd2 hQt2 hQd2
  let ST : SmoothCcTensor g 3 4 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 ΨT)
  let SD : SmoothCcTensor g 3 4 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 (ΨT - ΨU))
  let V1 : SmoothCcTensor g 3 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 2
      (deTurckLieTraceCoeff (I := I) (M := M) g gU σ) SD
  let V2 : SmoothCcTensor g 3 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 2
      (deTurckLieTraceCoeff (I := I) (M := M) g gT σ -
        deTurckLieTraceCoeff (I := I) (M := M) g gU σ) ST
  let Z1 : ℝ := H * Tb * (3 * Qd)
  let Z2 : ℝ := H * Td * (3 * Qt)
  have hSD :
      covariantJetNormSq (I := I) (M := M) g 2 SD ≤ (3 * Qd) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 SD ≤
          9 * covariantJetNormSq (I := I) (M := M) g 2 (ΨT - ΨU) :=
        slots_h2 (I := I) (M := M) hDim g _
      _ ≤ 9 * Qd ^ 2 :=
        mul_le_mul_of_nonneg_left hQd2 (by norm_num)
      _ = (3 * Qd) ^ 2 := by ring
  have hST :
      covariantJetNormSq (I := I) (M := M) g 2 ST ≤ (3 * Qt) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 ST ≤
          9 * covariantJetNormSq (I := I) (M := M) g 2 ΨT :=
        slots_h2 (I := I) (M := M) hDim g _
      _ ≤ 9 * Qt ^ 2 :=
        mul_le_mul_of_nonneg_left hQt2 (by norm_num)
      _ = (3 * Qt) ^ 2 := by ring
  have hZ1 : 0 ≤ Z1 :=
    mul_nonneg (mul_nonneg hH hTb)
      (mul_nonneg (by norm_num) hQd)
  have hZ2 : 0 ≤ Z2 :=
    mul_nonneg (mul_nonneg hH hTd)
      (mul_nonneg (by norm_num) hQt)
  have hV1 :
      covariantJetNormSq (I := I) (M := M) g 2 V1 ≤ Z1 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 V1 ≤
          Ca * covariantJetNormSq (I := I) (M := M) g 2
              (deTurckLieTraceCoeff (I := I) (M := M) g gU σ) *
            covariantJetNormSq (I := I) (M := M) g 2 SD := by
        simpa only [V1] using happ
          (deTurckLieTraceCoeff (I := I) (M := M) g gU σ) SD
      _ ≤ Ca * Tb ^ 2 * (3 * Qd) ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hTb2 hCa) hSD
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g SD)
          (mul_nonneg hCa (sq_nonneg Tb))
      _ = Z1 ^ 2 := by
        simp only [Z1]
        rw [← hHsq]
        ring
  have hV2 :
      covariantJetNormSq (I := I) (M := M) g 2 V2 ≤ Z2 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 V2 ≤
          Ca * covariantJetNormSq (I := I) (M := M) g 2
              (deTurckLieTraceCoeff (I := I) (M := M) g gT σ -
                deTurckLieTraceCoeff (I := I) (M := M) g gU σ) *
            covariantJetNormSq (I := I) (M := M) g 2 ST := by
        simpa only [V2] using happ
          (deTurckLieTraceCoeff (I := I) (M := M) g gT σ -
            deTurckLieTraceCoeff (I := I) (M := M) g gU σ) ST
      _ ≤ Ca * Td ^ 2 * (3 * Qt) ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hTd2 hCa) hST
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g ST)
          (mul_nonneg hCa (sq_nonneg Td))
      _ = Z2 ^ 2 := by
        simp only [Z2]
        rw [← hHsq]
        ring
  rw [liePiece_sub (I := I) (M := M) g gT gU σ ρ ΨT ΨU,
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M)]
  change covariantJetNormSq (I := I) (M := M) g 2 (V1 + V2) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (V1 + V2) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 V1 +
          covariantJetNormSq (I := I) (M := M) g 2 V2) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 V1 V2
    _ ≤ 2 * (Z1 ^ 2 + Z2 ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hV1 hV2) (by norm_num)
    _ ≤ (2 * (Z1 + Z2)) ^ 2 := by
      nlinarith [mul_nonneg hZ1 hZ2]
    _ = (C * (Tb * Qd + Td * Qt)) ^ 2 := by
      simp only [C, Z1, Z2]
      ring

end DifferentialGeometry.Analysis.Sobolev

end
