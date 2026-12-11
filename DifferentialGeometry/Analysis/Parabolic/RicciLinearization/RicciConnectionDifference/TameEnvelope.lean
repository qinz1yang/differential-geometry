module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.JetBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldCompositionSobolevBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.LoweredCoefficient
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.CoefficientContractionBounds
public import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.RicciConnectionDifference




open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
open _root_.DifferentialGeometry.Geometry.Curvature
open _root_.DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E


omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem pure_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁ =
      cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 2 := rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem lieCorrectionZeroPureDT_eq_pureTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 2 =
      pureTrace (I := I) (M := M) g₀ g₁ 2 := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem conn_norm_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ := by
  refine Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 1 (2 + i),
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 0 (3 + i)]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i x).symm)

omit [I.Boundaryless] in
private theorem core_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g₁ : SmoothRiemannianMetric I M) (A : ℝ)
    (hA : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤ A ^ 2) :
    (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2) ≤
      (3 * A) ^ 2 := by
  classical
  have hper : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ≤
        3 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ := by
    intro i
    rw [TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
      (I := I) (M := M) g₀ g₁,
      Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M),
      Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq (I := I) (M := M)]
    calc
      _ ≤ Real.sqrt (Module.finrank ℝ E) *
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))‖ :=
        iteratedCovGrad_slotExtend_norm_le (I := I) (M := M) g₀ 2 3 i _
      _ ≤ Real.sqrt (Module.finrank ℝ E) *
          (Real.sqrt (Module.finrank ℝ E) *
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖) :=
        mul_le_mul_of_nonneg_left
          (iteratedCovGrad_slotExtend_norm_le (I := I) (M := M) g₀ 1 2 i _)
          (Real.sqrt_nonneg _)
      _ = 3 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ := by
        rw [conn_norm_eq (I := I) (M := M) g₀ g₁ i, hDim]
        have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 :=
          Real.sq_sqrt (by norm_num)
        calc
          _ = Real.sqrt (3 : ℝ) ^ 2 *
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
                (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ := by ring_nf
          _ = _ := by rw [hs]
  have hsq : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 ≤
        9 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
    intro i
    have h := pow_le_pow_left₀ (norm_nonneg _) (hper i) 2
    nlinarith
  calc
    _ ≤ ∑ i ∈ Finset.range 3,
        9 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hsq i
    _ = 9 * (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ 9 * A ^ 2 := mul_le_mul_of_nonneg_left hA (by norm_num)
    _ = (3 * A) ^ 2 := by ring


private def ko0312 : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩


private def ko0213 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩


private def ko2301 : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩


private def ko1302 : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩


private def ko1203 : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩


private def ki102 : Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩


private def ki120 : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem slotPerm_smooth
    (ρ : Equiv.Perm (Fin 4)) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 4 I z) x
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 4 I x from
          ConnectionDifference.slotPermCLM (I := I) ρ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z)
    (φ := fun x : M => ConnectionDifference.slotPermCLM (I := I) ρ x)
  intro Y
  have h := ConnectionDifference.slotPermCLM_field_contMDiff
    (I := I) ρ (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk'
    (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) x t) rfl


private def slotPermutationCoefficient
    (g₀ : SmoothRiemannianMetric I M)
    (ρ : Equiv.Perm (Fin 4)) : SmoothCcTensor g₀ 4 4 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 4 I x from
          ConnectionDifference.slotPermCLM (I := I) ρ x)
      contMDiff_toFun := slotPerm_smooth (I := I) (M := M) ρ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem kernel_split
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁ =
      -(DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
            (slotPermutationCoefficient (I := I) (M := M) g₀ ko0312)
            (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ki102
        + DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermutationCoefficient (I := I) (M := M) g₀ ko0213)
              (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ki120
        + DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
            (slotPermutationCoefficient (I := I) (M := M) g₀ ko2301)
            (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
        + DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermutationCoefficient (I := I) (M := M) g₀ ko1302)
              (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ki102
        + DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermutationCoefficient (I := I) (M := M) g₀ ko1203)
              (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ki120) := rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem term_riemannianFiberNormSq
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
            (slotPermutationCoefficient (I := I) (M := M) g₀ σ)
            (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) := by
  refine riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
    (I := I) (M := M) g₀ 3 4 σ
    (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
    (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
      (slotPermutationCoefficient (I := I) (M := M) g₀ σ)
      (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))
    (fun y d => ?_) q x
  have hy :
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I y from
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
          (slotPermutationCoefficient (I := I) (M := M) g₀ σ)
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection y) d =
        ConnectionDifference.slotPermCLM (I := I) σ y
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I y from
            (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection y) d) := rfl
  rw [hy, ConnectionDifference.slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem fullTerm_riemannianFiberNormSq
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermutationCoefficient (I := I) (M := M) g₀ σ)
              (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) := by
  rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
    (I := I) (M := M) g₀ 3 4
    (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
      (slotPermutationCoefficient (I := I) (M := M) g₀ σ)
      (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ q x]
  exact term_riemannianFiberNormSq (I := I) (M := M) g₀ g₁ σ q x

omit [I.Boundaryless] in
private theorem term_norm
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (q : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
          (slotPermutationCoefficient (I := I) (M := M) g₀ σ)
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))‖ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
  refine Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 3 (4 + q),
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 3 (4 + q)]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      term_riemannianFiberNormSq (I := I) (M := M) g₀ g₁ σ q x)

omit [I.Boundaryless] in
private theorem fullTerm_norm
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (q : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
            (slotPermutationCoefficient (I := I) (M := M) g₀ σ)
            (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)‖ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
  refine Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 3 (4 + q),
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g₀ 3 (4 + q)]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      fullTerm_riemannianFiberNormSq (I := I) (M := M) g₀ g₁ σ ρ q x)

omit [I.Boundaryless] in
private theorem kernel_h2
    (g₀ g₁ : SmoothRiemannianMetric I M) (A : ℝ)
    (hA : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2) ≤ A ^ 2) :
    (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2) ≤
      (5 * A) ^ 2 := by
  classical
  have hsplit := kernel_split (I := I) (M := M) g₀ g₁
  have hper : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ≤
      5 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
    intro i
    rw [hsplit, iteratedCovGrad_neg, norm_neg,
      iteratedCovGrad_add, iteratedCovGrad_add,
      iteratedCovGrad_add, iteratedCovGrad_add]
    exact TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.norm_add_five_le_of_norm_eq
      (fullTerm_norm (I := I) (M := M) g₀ g₁ ko0312 ki102 i)
      (fullTerm_norm (I := I) (M := M) g₀ g₁ ko0213 ki120 i)
      (term_norm (I := I) (M := M) g₀ g₁ ko2301 i)
      (fullTerm_norm (I := I) (M := M) g₀ g₁ ko1302 ki102 i)
      (fullTerm_norm (I := I) (M := M) g₀ g₁ ko1203 ki120 i)
  have hsq : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2 ≤
      25 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 := by
    intro i
    have h := pow_le_pow_left₀ (norm_nonneg _) (hper i) 2
    nlinarith
  calc
    _ ≤ ∑ i ∈ Finset.range 3,
        25 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hsq i
    _ = 25 * (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ 25 * A ^ 2 := mul_le_mul_of_nonneg_left hA (by norm_num)
    _ = (5 * A) ^ 2 := by ring


theorem exists_linearizedRicciConnectionDifferenceOrderOneCoefficient_covariantJetNormSq_two_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
              (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨Capp, hCapp, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 3 4 2
  obtain ⟨Bt, hBt, htrace⟩ :=
    trace2_h2 (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨Bc0, Bc1, hBc0, hBc1, hconn⟩ :=
    connLow_tame (I := I) (M := M) hDim g₀ hδ₀
  let B0 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * (15 * Bc0 R)
  let B1 : ℝ → ℝ := fun R => Capp * (2 * Bt R) * (15 * Bc1 R)
  refine ⟨B0, B1, fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (mul_nonneg (by norm_num) (hBc0 R hR)), fun R hR => by
    exact mul_nonneg
      (mul_nonneg hCapp (mul_nonneg (by norm_num) (hBt R hR)))
      (mul_nonneg (by norm_num) (hBc1 R hR)), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  let pureF : SmoothCcTensor g₀ 4 2 :=
    Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁
  let R1 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123
  let R2 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm
  let R3 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
  have hcomb : TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁ =
      ((1 : ℝ) / 2) • (R1 + R2 - pureF - R3) := by
    simpa only [pureF, R1, R2, R3] using
      TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient_eq_reindex_combination
        (I := I) (M := M) g₀ g₁
  have hreindex : ∀ (ρ : Equiv.Perm (Fin 4)) (i : ℕ),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF ρ)‖ =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ := by
    intro ρ i
    rw [Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M),
      Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq (I := I) (M := M)]
  have hpure : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2) ≤
      (Bt R) ^ 2 := by
    have ht := htrace g₁ P htie hδ_le hδ_nonneg hbound
      (Equiv.refl (Fin 4)) R hR hP2
    calc
      _ = ∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 2
              (Equiv.refl (Fin 4)))‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [pureF]
        rw [lieCorrectionZeroTr, Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots
          (I := I) (M := M),
          Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq (I := I) (M := M),
          pure_eq (I := I) (M := M) g₀ g₁]
      _ ≤ (Bt R) ^ 2 := ht
  have hcastNorm : ∀ i : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ≤
      2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ := by
    intro i
    rw [hcomb, iteratedCovGrad_smul,
      iteratedCovGrad_sub, iteratedCovGrad_sub, iteratedCovGrad_add,
      norm_smul, Real.norm_eq_abs,
      show |(1 : ℝ) / 2| = 1 / 2 by norm_num]
    have h1 := norm_add_le
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R1)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R2)
    have h2 := norm_sub_le
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R1 +
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R2)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF)
    have h3 := norm_sub_le
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R1 +
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R2 -
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R3)
    rw [show ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R1‖ =
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ by
          exact hreindex TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 i,
      show ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R2‖ =
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ by
          exact hreindex TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm i] at h1
    rw [show ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R3‖ =
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ by
          exact hreindex TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks i] at h3
    linarith [norm_nonneg
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF)]
  have hcast : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤
      (2 * Bt R) ^ 2 := by
    have hsq : ∀ i : ℕ,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤
        4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2 := by
      intro i
      have h := pow_le_pow_left₀ (norm_nonneg _) (hcastNorm i) 2
      nlinarith
    calc
      _ ≤ ∑ i ∈ Finset.range 3,
          4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hsq i
      _ = 4 * (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i pureF‖ ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ 4 * (Bt R) ^ 2 :=
        mul_le_mul_of_nonneg_left hpure (by norm_num)
      _ = (2 * Bt R) ^ 2 := by ring
  have hconnLow := hconn g₁ P htie hδ_le hδ_nonneg hbound
    R A hR hA hP2 hP3
  have hcore := core_h2 (I := I) (M := M) hDim g₀ g₁
    (Bc0 R + Bc1 R * A) hconnLow
  have hkernel := kernel_h2 (I := I) (M := M) g₀ g₁
    (3 * (Bc0 R + Bc1 R * A)) hcore
  have hkernel' : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField
          (I := I) g₀ g₁)‖ ^ 2) ≤
      (15 * (Bc0 R + Bc1 R * A)) ^ 2 := by
    convert hkernel using 1 ; ring
  rw [TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp
    (I := I) (M := M) g₀ g₁]
  have hout := happ
      (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g₀ g₁)
      (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)
      (2 * Bt R) (15 * (Bc0 R + Bc1 R * A))
      (mul_nonneg (by norm_num) (hBt R hR))
      (mul_nonneg (by norm_num)
        (add_nonneg (hBc0 R hR) (mul_nonneg (hBc1 R hR) hA)))
      hcast hkernel'
  have hfactor :
      Capp * (2 * Bt R) * (15 * (Bc0 R + Bc1 R * A)) =
        B0 R + B1 R * A := by
    simp only [B0, B1]
    ring
  rw [← hfactor]
  exact hout




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.RicciConnectionDifference

end
