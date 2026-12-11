module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Coefficients
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.PerOrderEnvelopes
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.AntidiagonalTupleGridIntegral
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Metric.Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ricciCometricFourTraceCoefficientFib_contMDiff (g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 4 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I z) x
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x from
          Parabolic.RicciLinearization.ConnectionDifference.ricciCometricFourTraceCLM (I := I) g₁ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z)
    (φ := fun x : M => Parabolic.RicciLinearization.ConnectionDifference.ricciCometricFourTraceCLM (I := I) g₁ x)
  intro Y
  have hCK := Parabolic.RicciLinearization.ConnectionDifference.ricciCometricFourTraceCLM_field_contMDiff (I := I) g₁ (fun x => Y x) Y.contMDiff
  refine hCK.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x t) rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder1KernelFib_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 4 I z) x
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 4 I x from
          Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
            ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
    (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z)
    (φ := fun x : M => Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
      ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x))
  intro Y
  have hE1 := Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CLM_field_contMDiff (I := I) g₀ g₁
    (fun x => Y x) Y.contMDiff
  refine hE1.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) x t) rfl

def ricciCometricFourTraceCoefficient (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x from
          Parabolic.RicciLinearization.ConnectionDifference.ricciCometricFourTraceCLM (I := I) g₁ x)
      contMDiff_toFun := ricciCometricFourTraceCoefficientFib_contMDiff (I := I) g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

def linearizedRicciConnectionDifferenceOrder1KernelField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 3 4 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 4 I x from
          Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
            ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x))
      contMDiff_toFun := linearizedRicciConnectionDifferenceOrder1KernelFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem ricciCometricFourTraceCoefficient_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (ricciCometricFourTraceCoefficient (I := I) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 4 2 I x from
        Parabolic.RicciLinearization.ConnectionDifference.ricciCometricFourTraceCLM (I := I) g₁ x) := rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder1KernelField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 4 I x from
        Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)) := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀ g₁ =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
        (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rfl

def fourTraceCyclePerm123 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩

def fourTraceSwap13Perm : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩

def ricciQuadraticPermutationSwapBlocks :
    Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

abbrev fourTraceArgPerm0231 : Equiv.Perm (Fin 4) :=
  fourTraceCyclePerm123

abbrev fourTraceArgPerm0321 : Equiv.Perm (Fin 4) :=
  fourTraceSwap13Perm

abbrev fourTraceArgumentDoubleTransposition : Equiv.Perm (Fin 4) :=
  ricciQuadraticPermutationSwapBlocks

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ricciCometricFourTraceCoefficient_eq_reindex_combination
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ricciCometricFourTraceCoefficient (I := I) g₀ g₁ =
      ((1 : ℝ) / 2) •
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) fourTraceCyclePerm123
          + DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) fourTraceSwap13Perm
          - Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁
          - DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
                ricciQuadraticPermutationSwapBlocks) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma cometricDoubleTraceCoefficient_sub_doubleTrace_clm
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁
          - cometricDoubleTraceField (I := I) g₀ 2).toSection x) =
      CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 2 x - CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₀ 2 x := by
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  have hcast : (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁).toSection x
      = (cometricDoubleTraceField (I := I) g₁ 2).toSection x := rfl
  rw [hcast, cometricDoubleTraceField_toSection, cometricDoubleTraceField_toSection]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem cometricDoubleTraceCoefficient_eq_doubleTrace_add_ccOperatorFieldComp
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁ =
      cometricDoubleTraceField (I := I) g₀ 2 +
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2
          (cometricDoubleTraceField (I := I) g₀ 2)
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) := by
  classical
  have hsub : Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁
      - cometricDoubleTraceField (I := I) g₀ 2 =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2
        (cometricDoubleTraceField (I := I) g₀ 2)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    refine ContinuousLinearMap.ext (fun w => ?_)
    apply Tensor0SSpace.toModel_injective
    refine ContinuousMultilinearMap.ext (fun m => ?_)
    beta_reduce
    have hL : ((Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁
          - cometricDoubleTraceField (I := I) g₀ 2).toSection x) w =
        ((CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 2 x - CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₀ 2 x) w) :=
      congrArg (fun L : Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x => L w)
        (cometricDoubleTraceCoefficient_sub_doubleTrace_clm (I := I) g₀ g₁ x)
    rw [hL, cometricDoubleTraceFib_sub_toModel_eq (I := I) g₀ g₁ 2 x w m,
      OperatorField.operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply,
      cometricDoubleTraceField_toSection, cometricDoubleTraceFib_toModel,
      modelDoubleTrace_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection, slotInsertEndoFib_apply_eval, Fin.cons_zero,
      Fin.update_cons_zero]
    rfl
  rw [← hsub]; abel

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma fourTrace_riemannianFiberNormSq_smul (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (c : ℝ) (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (c • v) =
      c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (c • v),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left,
    tensorInnerPointwise_smul_right]
  ring

private lemma fourTrace_le_mul_one_add {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) :
    a ≤ a * (1 + w) := by
  nlinarith [mul_nonneg ha hw]

private lemma fourTrace_sq_add_tame {u v A D T : ℝ}
    (hu2 : u ^ 2 ≤ A * T) (hv2 : v ^ 2 ≤ D * T) :
    (u + v) ^ 2 ≤ (2 * A + 2 * D) * T := by
  nlinarith [sq_nonneg (u - v)]

private lemma fourTrace_half_four_le {n A B C : ℝ}
    (hA : A ≤ n + n) (hB : B ≤ A + n) (hC : C ≤ B + n) :
    (1 / 2 : ℝ) * C ≤ 2 * n := by
  linarith only [hA, hB, hC]

private lemma fourTrace_quarter_four_le {p A B C S : ℝ}
    (hA : A ≤ 2 * p + 2 * p) (hB : B ≤ 2 * A + 2 * p)
    (hC : C ≤ 2 * B + 2 * p) (hp : p ≤ S) (hS : 0 ≤ S) :
    (1 / 4 : ℝ) * C ≤ 22 * S := by
  linarith only [hA, hB, hC, hp, hS]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma fourTrace_norm_iterated_reindex (g : SmoothRiemannianMetric I M)
    (w : SmoothCcTensor g 4 2) (ρ : Equiv.Perm (Fin 4)) (q : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 4 2 q
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 w ρ)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 4 2 q w‖ := by
  rw [Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots (I := I) (M := M) g 4 2 w ρ q]
  exact Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq (I := I) (M := M) g 4 (2 + q)
    (CovariantGradient.iteratedCovGrad (I := I) g 4 2 q w) ρ

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma fourTrace_fiberNormSq_reindex (g : SmoothRiemannianMetric I M)
    (w : SmoothCcTensor g 4 2) (ρ : Equiv.Perm (Fin 4)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 w ρ).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x (w.toSection x) := by
  rw [DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots_toSection]
  exact Tensor.CovGrad.Permutation.riemannianFiberNormSq_reindexCoefficientInputSlotsFiber (I := I) (M := M) g 4 2 x
    ρ (w.toSection x)

theorem ricciCometricFourTraceCoefficient_fiberNormSq_sup_and_jetL2_bound_of_uniform_jet_bound
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (K : ℕ → ℝ), 0 ≤ Λ ∧ (∀ q, 0 ≤ K q) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            ((ricciCometricFourTraceCoefficient (I := I) g₀ g₁).toSection x) ≤ Λ ^ 2) ∧
        ∀ (q : ℕ),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q
              (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤
            K q * (1 + ∑ j ∈ Finset.range (q + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  set Φ : SmoothCcTensor g₀ 4 2 := cometricDoubleTraceField (I := I) g₀ 2 with hΦ_def
  obtain ⟨C_base, hC_base_nn, hC_base⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨K_t, hK_t_nn, hK_t⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  have hSΦ_ex : ∀ i : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i Φ).toSection x) ≤ K :=
    fun i => Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 4 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i Φ)
  choose SΦ hSΦ_nn hSΦ using hSΦ_ex
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := by rw [hfr_def]; exact Nat.cast_nonneg _
  have hfr3_nn : (0 : ℝ) ≤ fr ^ 3 := pow_nonneg hfr_nn 3
  set KW : ℕ → ℝ := fun q => fr ^ 3 * C_base q * K_t q with hKW_def
  have hKW_nn : ∀ q, 0 ≤ KW q := by
    intro q
    simp only [hKW_def]
    exact mul_nonneg (mul_nonneg hfr3_nn (hC_base_nn q)) (hK_t_nn q)
  set KD : ℕ → ℝ := fun l => diagonalGridGrowthFactor (E := E) l *
    (∑ i' ∈ Finset.range (l + 1), SΦ i') * (∑ q ∈ Finset.range (l + 1), KW q) with hKD_def
  have hKD_nn : ∀ l, 0 ≤ KD l := by
    intro l
    simp only [hKD_def]
    exact mul_nonneg (mul_nonneg (operatorFieldApplicationGdiag_nonneg _)
      (Finset.sum_nonneg (fun i' _ => hSΦ_nn i'))) (Finset.sum_nonneg (fun q _ => hKW_nn q))
  set aL : ℕ → ℝ := fun l => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l Φ‖ ^ 2 with haL_def
  have haL_nn : ∀ l, 0 ≤ aL l := by
    intro l; simp only [haL_def]; positivity
  set ΛT2 : ℝ := fr ^ 3 * C_base 0 with hΛT2_def
  have hΛT2_nn : 0 ≤ ΛT2 := by
    simp only [hΛT2_def]; exact mul_nonneg hfr3_nn (hC_base_nn 0)
  set Spure : ℝ := 2 * SΦ 0 + 2 * (SΦ 0 * ΛT2) with hSpure_def
  have hSpure_nn : 0 ≤ Spure := by
    simp only [hSpure_def]
    have h1 := hSΦ_nn 0
    have h2 : 0 ≤ SΦ 0 * ΛT2 := mul_nonneg (hSΦ_nn 0) hΛT2_nn
    exact add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg zero_le_two h2)
  have h22nn : (0 : ℝ) ≤ 22 * Spure := mul_nonneg (by norm_num) hSpure_nn
  refine ⟨Real.sqrt (22 * Spure), fun q => 4 * (2 * aL q + 2 * KD q),
    Real.sqrt_nonneg _, fun q => mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg zero_le_two (haL_nn q))
        (mul_nonneg zero_le_two (hKD_nn q))), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball
  have hwin1_nn : ∀ q : ℕ, 0 ≤ ∑ j ∈ Finset.range (q + 1),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun q => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hwin2_nn : ∀ q : ℕ, 0 ≤ ∑ j ∈ Finset.range (q + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun q => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hwmono : ∀ q : ℕ, (∑ j ∈ Finset.range (q + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤
      ∑ j ∈ Finset.range (q + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun q => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun j _ _ => sq_nonneg _)
  set pureF : SmoothCcTensor g₀ 4 2 :=
    Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁ with hpureF_def
  set R1 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF fourTraceCyclePerm123 with hR1_def
  set R2 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF fourTraceSwap13Perm with hR2_def
  set R3 : SmoothCcTensor g₀ 4 2 :=
    DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 pureF ricciQuadraticPermutationSwapBlocks with hR3_def
  have hcomb : ricciCometricFourTraceCoefficient (I := I) g₀ g₁ =
      ((1 : ℝ) / 2) • (R1 + R2 - pureF - R3) := by
    have h := ricciCometricFourTraceCoefficient_eq_reindex_combination (I := I) g₀ g₁
    rw [← hpureF_def, ← hR1_def, ← hR2_def, ← hR3_def] at h
    exact h
  have hR1n : ∀ q : ℕ, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q R1‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ := by
    intro q
    rw [hR1_def]
    exact fourTrace_norm_iterated_reindex (I := I) g₀ pureF fourTraceCyclePerm123 q
  have hR2n : ∀ q : ℕ, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q R2‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ := by
    intro q
    rw [hR2_def]
    exact fourTrace_norm_iterated_reindex (I := I) g₀ pureF fourTraceSwap13Perm q
  have hR3n : ∀ q : ℕ, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q R3‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ := by
    intro q
    rw [hR3_def]
    exact fourTrace_norm_iterated_reindex (I := I) g₀ pureF ricciQuadraticPermutationSwapBlocks q
  have hcast_norm : ∀ q : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ≤
        2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ := by
    intro q
    rw [hcomb, iteratedCovGrad_smul (I := I) g₀ 4 2 q,
      iteratedCovGrad_sub, iteratedCovGrad_sub, iteratedCovGrad_add,
      norm_smul, Real.norm_eq_abs, show |(1 : ℝ) / 2| = 1 / 2 from by norm_num]
    have ha := norm_add_le (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q R1)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q R2)
    have hb := norm_sub_le (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q R1
      + CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q R2) (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q pureF)
    have hc := norm_sub_le (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q R1
      + CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q R2 - CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q pureF)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q R3)
    rw [hR1n q, hR2n q] at ha
    rw [hR3n q] at hc
    exact fourTrace_half_four_le ha hb hc
  by_cases hMne : Nonempty M
  · obtain ⟨x₀⟩ := hMne
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr' : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr'
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      exact (not_lt_of_ge (le_trans habs_nn hbound)) hrhs_neg
    set W : SmoothCcTensor g₀ 4 4 :=
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
      with hW_def
    have hid : pureF = Φ + OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W := by
      have h := cometricDoubleTraceCoefficient_eq_doubleTrace_add_ccOperatorFieldComp (I := I) g₀ g₁
      rw [← hpureF_def, ← hΦ_def, ← hW_def] at h
      exact h
    have hΛT : ∀ x : M,
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 4 x (W.toSection x) ≤ ΛT2 := by
      intro x
      have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 3
        (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) 0 x
      simp only [CovariantGradient.iteratedCovGrad_zero] at h1
      rw [← hW_def, ← hfr_def] at h1
      have h2 := hC_base g₁ P htie hδ_le hδ0 hδ 0 x
      simp only [CovariantGradient.iteratedCovGrad_zero] at h2
      have hgrid0 : (∑ n ∈ Finset.range (0 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 0,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) = 1 := by
        simp only [zero_add, Finset.range_one, Finset.sum_singleton,
          Finset.Nat.antidiagonalTuple_zero_zero, Finset.univ_eq_empty,
          Finset.prod_empty, Finset.sum_const, Finset.card_singleton, one_smul]
      rw [hgrid0, mul_one] at h2
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 4 x (W.toSection x)
          ≤ fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
              ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)).toSection x) := h1
        _ ≤ fr ^ 3 * C_base 0 := mul_le_mul_of_nonneg_left h2 hfr3_nn
        _ = ΛT2 := hΛT2_def.symm
    have hstep2 : ∀ q : ℕ,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2 ≤
          KW q * (1 + ∑ j ∈ Finset.range (q + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      intro q
      obtain ⟨hgi, hgb⟩ := hK_t P hPball q
      have hpt : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x) ≤
            fr ^ 3 * C_base q *
              (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
        intro x
        have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) g₀ 3
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) q x
        rw [← hW_def, ← hfr_def] at h1
        have h2 := hC_base g₁ P htie hδ_le hδ0 hδ q x
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)
            ≤ fr ^ 3 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + q) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 q
                  (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                    (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) := h1
          _ ≤ fr ^ 3 * (C_base q *
                (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                  ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))) :=
              mul_le_mul_of_nonneg_left h2 hfr3_nn
          _ = fr ^ 3 * C_base q *
                (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                  ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) :=
              (mul_assoc _ _ _).symm
      have hint : MeasureTheory.Integrable
          (fun x => fr ^ 3 * C_base q *
            (∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := hgi.const_mul _
      have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 4 (4 + q)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W) _ hint hpt
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul]
      calc fr ^ 3 * C_base q *
              (∫ x, ∑ n ∈ Finset.range (q + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n q,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
          ≤ fr ^ 3 * C_base q * (K_t q * (1 + ∑ j ∈ Finset.range (q + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hgb (mul_nonneg hfr3_nn (hC_base_nn q))
        _ = KW q * (1 + ∑ j ∈ Finset.range (q + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
            simp only [hKW_def]
            exact (mul_assoc _ _ _).symm
    have hstep3 : ∀ l : ℕ,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)‖ ^ 2
          ≤
          KD l * (1 + ∑ j ∈ Finset.range (l + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      intro l
      have hpt : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l
                (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)).toSection x) ≤
            (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              (∑ q ∈ Finset.range (l + 1),
                riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)) := by
        intro x
        refine le_trans
          (DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
          (I := I) (M := M) g₀ l 4 4 2 Φ W x) ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg _)
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun i' _ => ?_)
        refine mul_le_mul (hSΦ i' x) ?_
          (Finset.sum_nonneg (fun q _ => riemannianFiberNormSq_nonneg _ _ _ _ _)) (hSΦ_nn i')
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun q _ _ => riemannianFiberNormSq_nonneg _ _ _ _ _)
        intro q hq
        rw [Finset.mem_range] at hq ⊢
        omega
      have hint : MeasureTheory.Integrable
          (fun x => (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
            (∑ q ∈ Finset.range (l + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) := by
        apply MeasureTheory.Integrable.const_mul
        apply MeasureTheory.integrable_finsetSum
        intro q _
        exact Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 4 (4 + q)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W)
      have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 4 (2 + l)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)) _
          hint hpt
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ (fun q _ =>
          Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 4 (4 + q)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W))]
      have hconv : ∀ q ∈ Finset.range (l + 1),
          (∫ x, riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + q) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) =
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2 := by
        intro q _
        rw [SmoothCcTensor.norm_def,
          Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 4 (4 + q)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W)]
      rw [Finset.sum_congr rfl hconv]
      have hWsum : ∑ q ∈ Finset.range (l + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2 ≤
          (∑ q ∈ Finset.range (l + 1), KW q) *
            (1 + ∑ j ∈ Finset.range (l + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun q hq => ?_)
        refine le_trans (hstep2 q) ?_
        refine mul_le_mul_of_nonneg_left ?_ (hKW_nn q)
        have hsub : ∑ j ∈ Finset.range (q + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
            ∑ j ∈ Finset.range (l + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
          rw [Finset.mem_range] at hq
          omega
        exact add_le_add (le_refl 1) hsub
      calc (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              (∑ q ∈ Finset.range (l + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 q W‖ ^ 2)
          ≤ (diagonalGridGrowthFactor (E := E) l * (∑ i' ∈ Finset.range (l + 1), SΦ i')) *
              ((∑ q ∈ Finset.range (l + 1), KW q) *
                (1 + ∑ j ∈ Finset.range (l + 1),
                  ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hWsum
              (mul_nonneg (operatorFieldApplicationGdiag_nonneg _) (Finset.sum_nonneg (fun i' _ => hSΦ_nn i')))
        _ = KD l * (1 + ∑ j ∈ Finset.range (l + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
            simp only [hKD_def]
            exact (mul_assoc _ _ _).symm
    have hpure_tame : ∀ l : ℕ,
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l pureF‖ ^ 2 ≤
          (2 * aL l + 2 * KD l) * (1 + ∑ j ∈ Finset.range (l + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      intro l
      rw [hid, iteratedCovGrad_add (I := I) g₀ 4 2 l Φ
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)]
      have haLl : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l Φ‖ ^ 2 ≤
          aL l * (1 + ∑ j ∈ Finset.range (l + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        have h1 : aL l = ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l Φ‖ ^ 2 := by simp only [haL_def]
        rw [← h1]
        exact fourTrace_le_mul_one_add (haL_nn l) (hwin1_nn l)
      have hsq := pow_le_pow_left₀ (norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l Φ +
          CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)))
        (norm_add_le (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l Φ)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 l (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W)))
            2
      exact hsq.trans (fourTrace_sq_add_tame haLl (hstep3 l))
    refine ⟨?_, ?_⟩
    · intro x
      rw [Real.sq_sqrt h22nn]
      have hpure0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
          (pureF.toSection x) ≤ Spure := by
        have hxid : pureF.toSection x = Φ.toSection x
            + (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W).toSection x := by
          rw [hid, SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
        rw [hxid]
        refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 2 x
          (Φ.toSection x) ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W).toSection x)) ?_
        have hΦ0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (Φ.toSection x) ≤ SΦ 0 := by
          have h := hSΦ 0 x
          simp only [CovariantGradient.iteratedCovGrad_zero] at h
          exact h
        have hD0 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
            ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 Φ W).toSection x) ≤ SΦ 0 * ΛT2 := by
          refine le_trans (OperatorField.riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 4 4 2 x
            (Φ.toSection x) (W.toSection x)) ?_
          exact mul_le_mul hΦ0 (hΛT x) (riemannianFiberNormSq_nonneg _ _ _ _ _) (hSΦ_nn 0)
        simp only [hSpure_def]
        exact add_le_add (mul_le_mul_of_nonneg_left hΦ0 zero_le_two)
          (mul_le_mul_of_nonneg_left hD0 zero_le_two)
      have hxcomb : (ricciCometricFourTraceCoefficient (I := I) g₀ g₁).toSection x =
          ((1 : ℝ) / 2) • (R1.toSection x + R2.toSection x
            - pureF.toSection x - R3.toSection x) := by
        rw [hcomb, SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
          SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
          SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
          SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
      rw [hxcomb, fourTrace_riemannianFiberNormSq_smul (I := I) (M := M) g₀ 4 2 x,
        show ((1 : ℝ) / 2) ^ 2 = 1 / 4 from by norm_num]
      have hR1x : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (R1.toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (pureF.toSection x) := by
        rw [hR1_def]
        exact fourTrace_fiberNormSq_reindex (I := I) g₀ pureF fourTraceCyclePerm123 x
      have hR2x : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (R2.toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (pureF.toSection x) := by
        rw [hR2_def]
        exact fourTrace_fiberNormSq_reindex (I := I) g₀ pureF fourTraceSwap13Perm x
      have hR3x : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (R3.toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x (pureF.toSection x) := by
        rw [hR3_def]
        exact fourTrace_fiberNormSq_reindex (I := I) g₀ pureF ricciQuadraticPermutationSwapBlocks x
      have hA := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 2 x
        (R1.toSection x) (R2.toSection x)
      have hB := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 4 2 x
        (R1.toSection x + R2.toSection x) (pureF.toSection x)
      have hC := riemannianFiberNormSq_sub_le (I := I) (M := M) g₀ 4 2 x
        (R1.toSection x + R2.toSection x - pureF.toSection x) (R3.toSection x)
      have hp_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 2 x (pureF.toSection x)
      rw [hR1x, hR2x] at hA
      rw [hR3x] at hC
      exact fourTrace_quarter_four_le hA hB hC hpure0 hSpure_nn
    · intro q
      have hc := hcast_norm q
      have hp := hpure_tame q
      have hsq := pow_le_pow_left₀ (norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q
        (ricciCometricFourTraceCoefficient (I := I) g₀ g₁))) hc 2
      have h4 : (2 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q pureF‖) ^ 2 =
          4 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ ^ 2 := by ring
      have hKq_nn : 0 ≤ 2 * aL q + 2 * KD q :=
        add_nonneg (mul_nonneg zero_le_two (haL_nn q))
          (mul_nonneg zero_le_two (hKD_nn q))
      have hmono : (1 + ∑ j ∈ Finset.range (q + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤
          1 + ∑ j ∈ Finset.range (q + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
        exact add_le_add (le_refl 1) (hwmono q)
      calc ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q
              (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ^ 2
          ≤ 4 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q pureF‖ ^ 2 := by rw [← h4]; exact hsq
        _ ≤ 4 * ((2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hp (by norm_num)
        _ ≤ 4 * ((2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hKq_nn) (by norm_num)
        _ = 4 * (2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := (mul_assoc _ _ _).symm
  · have hem : IsEmpty M := not_nonempty_iff.mp hMne
    refine ⟨fun x => (hem.false x).elim, ?_⟩
    intro q
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q
        (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    have hKq_nn : 0 ≤ 4 * (2 * aL q + 2 * KD q) :=
      mul_nonneg (by norm_num) (add_nonneg (mul_nonneg zero_le_two (haL_nn q))
        (mul_nonneg zero_le_two (hKD_nn q)))
    have hprod : 0 ≤ 4 * (2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) :=
      mul_nonneg hKq_nn (add_nonneg zero_le_one (hwin2_nn q))
    calc ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 q
            (ricciCometricFourTraceCoefficient (I := I) g₀ g₁)‖ ^ 2
        = 0 := by rw [hz]; norm_num
      _ ≤ 4 * (2 * aL q + 2 * KD q) * (1 + ∑ j ∈ Finset.range (q + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := hprod

def kernelOutputSlotCycleOneThreeTwo : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

def kernelOutputSlotSwapOneTwo : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩

def ricciQuadraticPermutationCycleZeroOneThreeTwo :
    Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

def ricciQuadraticPermutationCycleZeroOneTwo :
    Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

def ricciQuadraticPermutationSwapZeroOne :
    Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

def ricciQuadraticPermutationRotateInputs :
    Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

def kernelInputSlotSwapZeroOne : Equiv.Perm (Fin 3) := ricciQuadraticPermutationSwapZeroOne

def kernelInputSlotCycleZeroOneTwo : Equiv.Perm (Fin 3) := ricciQuadraticPermutationRotateInputs

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem contMDiff_slotPermCLM_section {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel d d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel d d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace d d I z) x
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace d d I x from Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) ρ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z)
    (φ := fun x : M => Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) ρ x)
  intro Y
  have h := Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM_field_contMDiff (I := I) ρ (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x t) rfl

def slotPermCc (g₀ : SmoothRiemannianMetric I M) {d : ℕ} (ρ : Equiv.Perm (Fin d)) :
    SmoothCcTensor g₀ d d where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace d d I x from Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) ρ x)
      contMDiff_toFun := contMDiff_slotPermCLM_section (I := I) (M := M) ρ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceContrInsertionFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 4 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 4 I z) x
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 4 I x from
          Parabolic.RicciLinearization.ConnectionDifference.connContrCLM (I := I) 2 1 x ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
    (V₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (V₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z)
    (φ := fun x : M => Parabolic.RicciLinearization.ConnectionDifference.connContrCLM (I := I) 2 1 x
      ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x))
  intro Y
  have h := Parabolic.RicciLinearization.ConnectionDifference.connContrCLM_field_contMDiff (I := I) 2 1
    (fun x => (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection.contMDiff
    (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I z) x t) rfl

def connectionDifferenceContravariantInsertionField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 3 4 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 4 I x from
          Parabolic.RicciLinearization.ConnectionDifference.connContrCLM (I := I) 2 1 x ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x))
      contMDiff_toFun := connectionDifferenceContrInsertionFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] theorem connectionDifferenceContravariantInsertionField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 4 I x from
        Parabolic.RicciLinearization.ConnectionDifference.connContrCLM (I := I) 2 1 x ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)) := rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem kernelField_eq_neg_term_combination (g₀ g₁ : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁ =
      -(DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
            (slotPermCc (I := I) (M := M) g₀ kernelOutputSlotCycleOneThreeTwo)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationSwapZeroOne
        + DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermCc (I := I) (M := M) g₀ kernelOutputSlotSwapOneTwo)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationRotateInputs
        + OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
          (slotPermCc (I := I) (M := M) g₀ ricciQuadraticPermutationSwapBlocks)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
        + DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermCc (I := I) (M := M) g₀ ricciQuadraticPermutationCycleZeroOneThreeTwo)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationSwapZeroOne
        + DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermCc (I := I) (M := M) g₀ ricciQuadraticPermutationCycleZeroOneTwo)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationRotateInputs) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem termOuter_riemannianFiberNormSq_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) := by
  refine riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 3 4
    σ
    (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))
    (fun y d => ?_) q x
  have hy : (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I y from
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection y) d =
      Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) σ y
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I y →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I y from
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection y) d) := rfl
  rw [hy, Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem term_riemannianFiberNormSq_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) := by
  rw [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 3 4
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ q x]
  exact termOuter_riemannianFiberNormSq_eq (I := I) (M := M) g₀ g₁ σ q x

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem termOuter_riemannianFiberNormSq0_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
  have h := termOuter_riemannianFiberNormSq_eq (I := I) (M := M) g₀ g₁ σ 0 x
  simpa only [CovariantGradient.iteratedCovGrad_zero] using h

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem term_riemannianFiberNormSq0_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        ((DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
  have h := term_riemannianFiberNormSq_eq (I := I) (M := M) g₀ g₁ σ ρ 0 x
  simpa only [CovariantGradient.iteratedCovGrad_zero] using h

omit [I.Boundaryless] in
private theorem termOuter_norm_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (q : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
  refine Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 3 (4 + q)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))),
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 3 (4 + q)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))]
  have hpt : (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))).toSection x)) =
      (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x)) :=
    funext fun x => termOuter_riemannianFiberNormSq_eq (I := I) (M := M) g₀ g₁ σ q x
  rw [hpt]

omit [I.Boundaryless] in
private theorem term_norm_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (q : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
  refine Tensor.CovGrad.ConnectionDifference.eq_of_nonneg_of_sq_eq_sq (norm_nonneg _) (norm_nonneg _) ?_
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 3 (4 + q)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)),
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 3 (4 + q)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))]
  have hpt : (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ σ)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ρ)).toSection x)) =
      (fun x => riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 q
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x)) :=
    funext fun x => term_riemannianFiberNormSq_eq (I := I) (M := M) g₀ g₁ σ ρ q x
  rw [hpt]

lemma norm_add_five_le_of_norm_eq {V : Type*} [SeminormedAddCommGroup V] {a b c d e : V} {n : ℝ}
    (ha : ‖a‖ = n) (hb : ‖b‖ = n) (hc : ‖c‖ = n) (hd : ‖d‖ = n) (he : ‖e‖ = n) :
    ‖a + b + c + d + e‖ ≤ 5 * n := by
  have t1 := norm_add_le (a + b + c + d) e
  have t2 := norm_add_le (a + b + c) d
  have t3 := norm_add_le (a + b) c
  have t4 := norm_add_le a b
  linarith

def connectionDifferenceLowOrderPermutation :
    Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

def connectionDifferenceContractionInputCycleZeroTwoOne : Equiv.Perm (Fin 3) := connectionDifferenceLowOrderPermutation

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    connectionDifferenceContravariantInsertionField (I := I) g₀ g₁ =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)))
        connectionDifferenceLowOrderPermutation := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  refine ContinuousLinearMap.ext (fun D => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun u => ?_)
  have hL : Tensor0SSpace.toModel
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) :
            TangentSpace I x) : E), u 0, u 1] := by
    rw [show ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) D) =
        Parabolic.RicciLinearization.ConnectionDifference.connContrCLM (I := I) 2 1 x ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) D from rfl]
    exact Parabolic.RicciLinearization.ConnectionDifference.connectionContraction_two_one_insert (I := I) (M := M) g₁ g₀ x D u
  have hR : Tensor0SSpace.toModel
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)))
          connectionDifferenceLowOrderPermutation).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) :
            TangentSpace I x) : E), u 0, u 1] := by
    set D' : Tensor0SSpace 3 I x := Tensor0SSpace.ofModel (I := I) (x := x)
      (ContinuousMultilinearMap.domDomCongr connectionDifferenceLowOrderPermutation
        (Tensor0SSpace.toModel D)) with hD'_def
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    have h1 : ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)))
          connectionDifferenceLowOrderPermutation).toSection x) D) =
        OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 2 3 x
          (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 1 2 x
            (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
              (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)) D' := by
      rw [hD'_def]
      exact DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber_apply (I := I) 3 4 connectionDifferenceLowOrderPermutation x _ D
    rw [h1]
    conv_lhs => rw [show u = Fin.cons (u 0) (Matrix.vecTail u) from (Fin.cons_self_tail u).symm]
    rw [OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) 2 3 x
      (OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) 1 2 x
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)) D' (u 0) (Matrix.vecTail u)]
    conv_lhs => rw [show Matrix.vecTail u = Fin.cons (Matrix.vecTail u 0)
      (Matrix.vecTail (Matrix.vecTail u)) from (Fin.cons_self_tail (Matrix.vecTail u)).symm]
    rw [OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) 1 2 x
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
      (Matrix.vecTail u 0) (Matrix.vecTail (Matrix.vecTail u))]
    rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x)
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
            (e.symm (Matrix.vecTail u 0))))
        (Matrix.vecTail (Matrix.vecTail u)) =
        Tensor0SSpace.toModel
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x)
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
            (e.symm (Matrix.vecTail u 0)))
          (fun _ : Fin 1 => ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((u 2 : E)) ((u 3 : E)) : TangentSpace I x) : E)) from rfl]
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 1)
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
      (Matrix.vecTail u 0)
      (fun _ : Fin 1 => ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        ((u 2 : E)) ((u 3 : E)) : TangentSpace I x) : E))]
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 2) D' (u 0)
      (Fin.cons (Matrix.vecTail u 0)
        (fun _ : Fin 1 => ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((u 2 : E)) ((u 3 : E)) : TangentSpace I x) : E)))]
    rw [hD'_def, Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  exact hL.trans hR.symm

theorem connectionDifferenceContravariantInsertionField_order0sup_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (K : ℕ → ℝ), 0 ≤ Λ ∧ (∀ l, 0 ≤ K l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
            ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) ≤ Λ ^ 2) ∧
        ∀ (l : ℕ),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 ≤
            K l * (1 + ∑ j ∈ Finset.range (l + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨K_t, hK_t_nn, hK_t⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  obtain ⟨Cemb, hCemb_nn, hCemb⟩ :=
    DifferentialGeometry.Analysis.Spectral.deTurckSmoothRemainderDiff_supercritical_pointwise_jet_le_fixedWindow
      (I := I) (M := M) g₀ a ha_super
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : (0 : ℝ) ≤ fr := by rw [hfr_def]; exact Nat.cast_nonneg _
  have hfr2_nn : (0 : ℝ) ≤ fr ^ 2 := sq_nonneg fr
  have hemb_nn : (0 : ℝ) ≤ Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2 := by positivity
  set Λ2 : ℝ := fr ^ 2 * CA 0 * (1 + Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2) with hΛ2_def
  have hΛ2_nn : 0 ≤ Λ2 := by
    simp only [hΛ2_def]
    exact mul_nonneg (mul_nonneg hfr2_nn (hCA_nn 0)) (by linarith)
  refine ⟨Real.sqrt Λ2, fun l => fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k),
    Real.sqrt_nonneg _,
    fun l => mul_nonneg (mul_nonneg hfr2_nn (hCA_nn l))
      (Finset.sum_nonneg (fun k _ => hK_t_nn k)), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball
  have hwin2_nn : ∀ l : ℕ, 0 ≤ ∑ j ∈ Finset.range (l + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    fun l => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hMne : Nonempty M
  · obtain ⟨x₀⟩ := hMne
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr' : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr'
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    have hcore_pt : ∀ (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) ≤
          fr ^ 2 * CA l * ∑ k ∈ Finset.range (l + 2),
            (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
      intro l x
      have h0 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
                (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
                  (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)))).toSection x) := by
        rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two (I := I) (M := M) g₀ g₁]
        exact riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 3 4
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)))
          connectionDifferenceLowOrderPermutation l x
      have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)))).toSection x) ≤
          fr * riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 l
              (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x) :=
        riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 3
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)) l x
      have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 l
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
              (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x) ≤
          fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
              (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) :=
        riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2
          (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) l x
      have h3 : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
          CA l * ∑ k ∈ Finset.range (l + 2),
            (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by
        exact hCA g₁ P htie hδ_le hδ0 hδ l x
      rw [h0]
      refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 hfr_nn) ?_)
      calc fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x))
          = fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) := by ring
        _ ≤ fr ^ 2 * (CA l * ∑ k ∈ Finset.range (l + 2),
              (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))) :=
            mul_le_mul_of_nonneg_left h3 hfr2_nn
        _ = fr ^ 2 * CA l * ∑ k ∈ Finset.range (l + 2),
              (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) := by ring
    refine ⟨?_, ?_⟩
    · intro x
      have h := hcore_pt 0 x
      simp only [CovariantGradient.iteratedCovGrad_zero, Nat.add_zero, Nat.zero_add] at h
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h
      have hS0 : (∑ n ∈ Finset.range (0 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 0,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) = 1 := by
        simp
      have hS1_le : (∑ n ∈ Finset.range (1 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 1,
          ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) ≤
          Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2 := by
        have hS1 : (∑ n ∈ Finset.range (1 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 1,
            ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) =
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Finset.Nat.antidiagonalTuple_zero_succ, Finset.univ_eq_empty,
            Finset.prod_empty, Finset.sum_const, Finset.card_empty, zero_nsmul,
            Finset.Nat.antidiagonalTuple_one, Nat.succ_eq_add_one, Nat.reduceAdd,
            Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton,
            Finset.sum_singleton, Matrix.cons_val_zero, CovariantGradient.iteratedCovGrad_succ, Nat.add_zero,
            CovariantGradient.iteratedCovGrad_zero, zero_add]
        rw [hS1]
        have hmem : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 1) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x) ≤
            ∑ m ∈ Finset.range 3, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x) :=
          Finset.single_le_sum
            (f := fun m => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 m P).toSection x))
            (fun m _ => riemannianFiberNormSq_nonneg _ _ _ _ _)
            (by norm_num : (1 : ℕ) ∈ Finset.range 3)
        refine le_trans hmem (le_trans (hCemb P x) ?_)
        have hsum_le : (∑ i ∈ Finset.range (a + 1 + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2) ≤ ((a : ℝ) + 2) * R ^ 2 := by
          have hle : ∀ i ∈ Finset.range (a + 1 + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2 ≤ R ^ 2 := by
            intro i hi
            rw [Finset.mem_range] at hi
            exact pow_le_pow_left₀ (norm_nonneg _) (hPball i (by omega)) 2
          refine le_trans (Finset.sum_le_sum hle) ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hcast : ((a + 1 + 1 : ℕ) : ℝ) = (a : ℝ) + 2 := by push_cast; ring
          rw [hcast]
        calc Cemb ^ 2 * ∑ i ∈ Finset.range (a + 1 + 1),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 i P‖ ^ 2
            ≤ Cemb ^ 2 * (((a : ℝ) + 2) * R ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (sq_nonneg Cemb)
          _ = Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2 := by ring
      rw [Real.sq_sqrt hΛ2_nn, hΛ2_def]
      rw [hS0] at h
      have hstep : fr ^ 2 * CA 0 *
          (1 + ∑ n ∈ Finset.range (1 + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n 1,
            ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)) ≤
          fr ^ 2 * CA 0 * (1 + Cemb ^ 2 * ((a : ℝ) + 2) * R ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hS1_le])
          (mul_nonneg hfr2_nn (hCA_nn 0))
      linarith [h, hstep]
    · intro l
      have hint_k : ∀ k : ℕ, MeasureTheory.Integrable
          (fun x => ∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
        fun k => (hK_t P hPball k).1
      have hint : MeasureTheory.Integrable
          (fun x => fr ^ 2 * CA l * ∑ k ∈ Finset.range (l + 2),
            (∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)))
          (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
        (MeasureTheory.integrable_finsetSum _ (fun k _ => hint_k k)).const_mul _
      have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 3 (4 + l)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))
        _ hint (fun x => hcore_pt l x)
      refine le_trans hkey ?_
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ (fun k _ => hint_k k)]
      have hsum : (∑ k ∈ Finset.range (l + 2),
            ∫ x, ∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
          (∑ k ∈ Finset.range (l + 2), K_t k) *
            (1 + ∑ j ∈ Finset.range (l + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun k hk => ?_)
        refine le_trans (hK_t P hPball k).2 ?_
        refine mul_le_mul_of_nonneg_left ?_ (hK_t_nn k)
        have hmono : (∑ j ∈ Finset.range (k + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤
            ∑ j ∈ Finset.range (l + 2), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
          rw [Finset.mem_range] at hk
          omega
        linarith
      calc fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2),
              ∫ x, ∑ n ∈ Finset.range (k + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n, riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
                ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
          ≤ fr ^ 2 * CA l * ((∑ k ∈ Finset.range (l + 2), K_t k) *
              (1 + ∑ j ∈ Finset.range (l + 2),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum (mul_nonneg hfr2_nn (hCA_nn l))
        _ = fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k) *
              (1 + ∑ j ∈ Finset.range (l + 2),
                ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by ring
  · have hem : IsEmpty M := not_nonempty_iff.mp hMne
    refine ⟨fun x => (hem.false x).elim, ?_⟩
    intro l
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    have hK_nn : 0 ≤ fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k) :=
      mul_nonneg (mul_nonneg hfr2_nn (hCA_nn l)) (Finset.sum_nonneg (fun k _ => hK_t_nn k))
    calc ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2
        = 0 := by rw [hz]; norm_num
      _ ≤ fr ^ 2 * CA l * (∑ k ∈ Finset.range (l + 2), K_t k) *
            (1 + ∑ j ∈ Finset.range (l + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) :=
          mul_nonneg hK_nn (by linarith [hwin2_nn l])

theorem linearizedRicciConnectionDifferenceOrder1KernelField_order0sup_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (K : ℕ → ℝ), 0 ≤ Λ ∧ (∀ l, 0 ≤ K l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
            ((linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁).toSection x) ≤ Λ ^ 2) ∧
        ∀ (l : ℕ),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
              (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2 ≤
            K l * (1 + ∑ j ∈ Finset.range (l + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  obtain ⟨Λc, Kc, hΛc, hKc_nn, hcfeed⟩ :=
    connectionDifferenceContravariantInsertionField_order0sup_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨Real.sqrt 46 * Λc, fun l => 25 * Kc l,
    mul_nonneg (Real.sqrt_nonneg _) hΛc, fun l => by linarith [hKc_nn l], ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball
  obtain ⟨hcsup, hctame⟩ := hcfeed g₁ P hδ_le hδ htie hPball
  have hcomb := kernelField_eq_neg_term_combination (I := I) g₀ g₁
  refine ⟨?_, ?_⟩
  · intro x
    have hL2 : (Real.sqrt 46 * Λc) ^ 2 = 46 * Λc ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 46)]
    rw [hL2]
    have hx : (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁).toSection x =
        -((DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
              (slotPermCc (I := I) (M := M) g₀ kernelOutputSlotCycleOneThreeTwo)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationSwapZeroOne).toSection x
          + (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
                (slotPermCc (I := I) (M := M) g₀ kernelOutputSlotSwapOneTwo)
                (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationRotateInputs).toSection x
          + (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
            (slotPermCc (I := I) (M := M) g₀ ricciQuadraticPermutationSwapBlocks)
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x
          + (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
                (slotPermCc (I := I) (M := M) g₀ ricciQuadraticPermutationCycleZeroOneThreeTwo)
                (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationSwapZeroOne).toSection x
          + (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
                (slotPermCc (I := I) (M := M) g₀ ricciQuadraticPermutationCycleZeroOneTwo)
                (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationRotateInputs).toSection
                  x) := by
      rw [hcomb]
      rfl
    rw [hx]
    set b1 := (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ kernelOutputSlotCycleOneThreeTwo)
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationSwapZeroOne).toSection x with
          hb1
    set b2 := (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ kernelOutputSlotSwapOneTwo)
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationRotateInputs).toSection x with hb2
    set b3 := (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4
      (slotPermCc (I := I) (M := M) g₀ ricciQuadraticPermutationSwapBlocks)
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x with hb3
    set b4 := (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ ricciQuadraticPermutationCycleZeroOneThreeTwo)
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationSwapZeroOne).toSection x with
          hb4
    set b5 := (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 4 (slotPermCc (I := I) (M := M) g₀ ricciQuadraticPermutationCycleZeroOneTwo)
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) ricciQuadraticPermutationRotateInputs).toSection x with hb5
    have hneg : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
        (-(b1 + b2 + b3 + b4 + b5)) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x (b1 + b2 + b3 + b4 + b5) := by
      rw [show -(b1 + b2 + b3 + b4 + b5) = ((-1 : ℝ)) • (b1 + b2 + b3 + b4 + b5) from
        (neg_one_smul ℝ _).symm, fourTrace_riemannianFiberNormSq_smul]
      norm_num
    rw [hneg]
    have e1 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x b1 =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
      rw [hb1]; exact term_riemannianFiberNormSq0_eq (I := I) (M := M) g₀ g₁ kernelOutputSlotCycleOneThreeTwo
        ricciQuadraticPermutationSwapZeroOne x
    have e2 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x b2 =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
      rw [hb2]; exact term_riemannianFiberNormSq0_eq (I := I) (M := M) g₀ g₁ kernelOutputSlotSwapOneTwo ricciQuadraticPermutationRotateInputs
        x
    have e3 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x b3 =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
      rw [hb3]; exact termOuter_riemannianFiberNormSq0_eq (I := I) (M := M) g₀ g₁ ricciQuadraticPermutationSwapBlocks x
    have e4 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x b4 =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
      rw [hb4]; exact term_riemannianFiberNormSq0_eq (I := I) (M := M) g₀ g₁ ricciQuadraticPermutationCycleZeroOneThreeTwo
        ricciQuadraticPermutationSwapZeroOne x
    have e5 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x b5 =
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 4 x
          ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) := by
      rw [hb5]; exact term_riemannianFiberNormSq0_eq (I := I) (M := M) g₀ g₁ ricciQuadraticPermutationCycleZeroOneTwo ricciQuadraticPermutationRotateInputs
        x
    have hA1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 4 x b1 b2
    have hA2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 4 x (b1 + b2) b3
    have hA3 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 4 x (b1 + b2 + b3) b4
    have hA4 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 4 x (b1 + b2 + b3 + b4) b5
    have hcore0 := hcsup x
    have hc_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 3 4 x
      ((connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x)
    linarith [hA1, hA2, hA3, hA4, e1, e2, e3, e4, e5, hcore0, hc_nn]
  · intro l
    have h5 : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ≤
        5 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ := by
      rw [hcomb, iteratedCovGrad_neg, norm_neg, iteratedCovGrad_add, iteratedCovGrad_add,
        iteratedCovGrad_add, iteratedCovGrad_add]
      exact norm_add_five_le_of_norm_eq
        (term_norm_eq (I := I) (M := M) g₀ g₁ kernelOutputSlotCycleOneThreeTwo ricciQuadraticPermutationSwapZeroOne l)
        (term_norm_eq (I := I) (M := M) g₀ g₁ kernelOutputSlotSwapOneTwo ricciQuadraticPermutationRotateInputs l)
        (termOuter_norm_eq (I := I) (M := M) g₀ g₁ ricciQuadraticPermutationSwapBlocks l)
        (term_norm_eq (I := I) (M := M) g₀ g₁ ricciQuadraticPermutationCycleZeroOneThreeTwo ricciQuadraticPermutationSwapZeroOne l)
        (term_norm_eq (I := I) (M := M) g₀ g₁ ricciQuadraticPermutationCycleZeroOneTwo ricciQuadraticPermutationRotateInputs l)
    have hsq := pow_le_pow_left₀ (norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
      (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁))) h5 2
    have h25 : (5 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖) ^ 2 =
        25 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 := by ring
    have hct := hctame l
    calc ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
            (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)‖ ^ 2
        ≤ 25 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)‖ ^ 2 := by rw [← h25]; exact hsq
      _ ≤ 25 * (Kc l * (1 + ∑ j ∈ Finset.range (l + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) := by linarith
      _ = 25 * Kc l * (1 + ∑ j ∈ Finset.range (l + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by ring




end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne

end
