module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.H2
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.PrincipalCometricH2
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.H2
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.H2
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.InverseH2
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private abbrev rank4H2 (g : SmoothRiemannianMetric I M) :=
  Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 4 (2 : ℝ)

private abbrev rank4End (g : SmoothRiemannianMetric I M) :=
  rank4H2 (I := I) (M := M) g →L[ℝ]
    rank4H2 (I := I) (M := M) g

private local instance rank4EndNorm
    (g : SmoothRiemannianMetric I M) :
    NormedAddCommGroup (rank4End (I := I) (M := M) g) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance rank4EndSpace
    (g : SmoothRiemannianMetric I M) :
    NormedSpace ℝ (rank4End (I := I) (M := M) g) :=
  ContinuousLinearMap.toNormedSpace

private noncomputable def diffCoeff4
    (g a b : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 4 4 :=
  Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
    (metricComparisonDifferenceEndomorphismField (I := I) a b)

private noncomputable def fullCoeff4
    (g a b : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 4 4 :=
  Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
    (metricComparisonEndomorphismField (I := I) (M := M) a b)

private noncomputable def diffH2
    (g a b : SmoothRiemannianMetric I M) :
    rank4End (I := I) (M := M) g :=
  appHs (I := I) (M := M) g 4 4 2
    (diffCoeff4 (I := I) (M := M) g a b)

private noncomputable def fullH2
    (g a b : SmoothRiemannianMetric I M) :
    rank4End (I := I) (M := M) g :=
  appHs (I := I) (M := M) g 4 4 2
    (fullCoeff4 (I := I) (M := M) g a b)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
lemma symmRaiseEndo_eq_metricComparisonDifferenceEndomorphismField
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    symmRaiseEndo (I := I) (M := M) g₀ T =
      metricComparisonDifferenceEndomorphismField (I := I) g₁ g₀ := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  apply (DifferentialGeometry.Geometry.Metric.metricFlatMap (I := I) g₀ x).injective
  ext w
  rw [DifferentialGeometry.Geometry.Metric.metricFlatMap_apply, DifferentialGeometry.Geometry.Metric.metricFlatMap_apply]
  rw [symmRaiseEndo_apply, inner_symmRaiseEndo]
  rw [show metricComparisonDifferenceEndomorphismField (I := I) g₁ g₀ x =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₁ g₀ x from rfl]
  rw [DifferentialGeometry.Geometry.Metric.inner_g1_metricComparisonDifferenceEndomorphism (I := I) g₁ g₀ x v w]
  rw [htie x v w]
  ring

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma perturbCoeff_eq_diff
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g₀ T =
      diffCoeff4 (I := I) (M := M) g₀ g₁ g₀ := by
  rw [MetricPerturbation.metricPerturbationCoefficientH2, diffCoeff4,
    symmRaiseEndo_eq_metricComparisonDifferenceEndomorphismField (I := I) (M := M) g₀ g₁ T htie]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma fullField_decomp
    (g a b : SmoothRiemannianMetric I M) :
    metricComparisonEndomorphismField (I := I) (M := M) a b =
      metricComparisonDifferenceEndomorphismField (I := I) a b +
        metricComparisonEndomorphismField (I := I) (M := M) g g := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  rw [metricComparisonEndomorphismField_apply]
  rw [show ((metricComparisonDifferenceEndomorphismField (I := I) a b +
      metricComparisonEndomorphismField (I := I) (M := M) g g) x) =
      metricComparisonDifferenceEndomorphismField (I := I) a b x +
        metricComparisonEndomorphismField (I := I) (M := M) g g x from by
    rw [ContMDiffSection.coe_add]
    rfl]
  rw [add_apply]
  rw [show metricComparisonDifferenceEndomorphismField (I := I) a b x =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) a b x from rfl]
  rw [metricComparisonEndomorphismField_apply]
  rw [metricComparisonEndomorphism_eq_diff_add_id]
  rw [metricComparisonEndomorphism_apply, DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma fullCoeff_decomp
    (g a b : SmoothRiemannianMetric I M) :
    fullCoeff4 (I := I) (M := M) g a b =
      diffCoeff4 (I := I) (M := M) g a b +
        fullCoeff4 (I := I) (M := M) g g g := by
  rw [fullCoeff4, diffCoeff4, fullCoeff4,
    fullField_decomp (I := I) (M := M) g a b,
    Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_add]

private lemma fullH2_decomp
    (g a b : SmoothRiemannianMetric I M) :
    fullH2 (I := I) (M := M) g a b =
      diffH2 (I := I) (M := M) g a b +
        fullH2 (I := I) (M := M) g g g := by
  apply ContinuousLinearMap.ext
  intro U
  simp only [fullH2, diffH2, add_apply]
  rw [fullCoeff_decomp (I := I) (M := M) g a b]
  exact appHs_add (I := I) (M := M) g 4 4 2
    (diffCoeff4 (I := I) (M := M) g a b)
    (fullCoeff4 (I := I) (M := M) g g g) U

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma fullCoeff_self
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 4) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 4
        (fullCoeff4 (I := I) (M := M) g g g) W = W := by
  apply Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  simp only [Tensor.CovGrad.UnitModel.unitModel]
  rw [OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  simp only [fullCoeff4, Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection,
    metricComparisonEndomorphismField_apply]
  have hid : metricComparisonEndomorphism (I := I) g g x =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [metricComparisonEndomorphism_apply, DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM,
      ContinuousLinearMap.id_apply]
  change metricComparisonEndomorphism (I := I) g g x =
    ContinuousLinearMap.id ℝ (TangentSpace I x) at hid
  rw [hid, Tensor.CovGrad.OperatorField.Calculus.slotInsertFib_id, ContinuousLinearMap.id_comp]

private lemma fullH2_self
    (g : SmoothRiemannianMetric I M) :
    fullH2 (I := I) (M := M) g g g = 1 := by
  rw [ContinuousLinearMap.one_def]
  apply ContinuousLinearMap.ext
  intro U
  let ι := ccToHsLin (I := I) (M := M) g 4 (2 : ℝ)
  have hdense : DenseRange ι :=
    ccToHsLin_dense (I := I) (M := M) g 4 (by positivity)
  have hfun := hdense.equalizer
    (fullH2 (I := I) (M := M) g g g).continuous
    (ContinuousLinearMap.id ℝ
      (rank4H2 (I := I) (M := M) g)).continuous (by
      funext W
      simp only [Function.comp_apply, ι, ccToHsLin_apply,
        ContinuousLinearMap.id_apply]
      calc
        fullH2 (I := I) (M := M) g g g
            (CovariantJet.ccTensorToHs (I := I) (M := M) g 4 (2 : ℝ) W) =
            CovariantJet.ccTensorToHs (I := I) (M := M) g 4 (2 : ℝ)
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 4
                (fullCoeff4 (I := I) (M := M) g g g) W) := by
                  exact appHs_apply_ccTensorToHs (I := I) (M := M) g 4 4 2
                    (fullCoeff4 (I := I) (M := M) g g g) W
        _ = CovariantJet.ccTensorToHs (I := I) (M := M) g 4 (2 : ℝ) W := by
          rw [fullCoeff_self (I := I) (M := M) g W])
  exact congrFun hfun U

private lemma fullH2_sub_one
    (g a b : SmoothRiemannianMetric I M) :
    fullH2 (I := I) (M := M) g a b - 1 =
      diffH2 (I := I) (M := M) g a b := by
  rw [fullH2_decomp (I := I) (M := M) g a b,
    fullH2_self (I := I) (M := M) g]
  abel

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma raised_cancel
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (metricComparisonEndomorphism (I := I) g₁ g₀ x).comp
        (metricComparisonEndomorphism (I := I) g₀ g₁ x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  simpa only [metricComparisonEndomorphism] using
    DifferentialGeometry.Geometry.Metric.metricComparisonEndomorphism_comp_eq_id
      (I := I) (M := M) g₀ g₁ x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma fullCoeff_cancel
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g₀ 0 4) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 4
        (fullCoeff4 (I := I) (M := M) g₀ g₀ g₁)
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 4
          (fullCoeff4 (I := I) (M := M) g₀ g₁ g₀) W) = W := by
  apply Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  simp only [Tensor.CovGrad.UnitModel.unitModel]
  rw [OperatorField.Defs.Spectral.operatorFieldApplication_toSection, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  rw [← ContinuousLinearMap.comp_assoc]
  simp only [fullCoeff4, Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection,
    metricComparisonEndomorphismField_apply]
  rw [Tensor.CovGrad.OperatorField.Calculus.slotInsertFib_comp, raised_cancel, Tensor.CovGrad.OperatorField.Calculus.slotInsertFib_id,
    ContinuousLinearMap.id_comp]

private lemma fullH2_mul
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    fullH2 (I := I) (M := M) g₀ g₀ g₁ *
        fullH2 (I := I) (M := M) g₀ g₁ g₀ = 1 := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
  apply ContinuousLinearMap.ext
  intro U
  let ι := ccToHsLin (I := I) (M := M) g₀ 4 (2 : ℝ)
  let L := (fullH2 (I := I) (M := M) g₀ g₀ g₁).comp
    (fullH2 (I := I) (M := M) g₀ g₁ g₀)
  let R := ContinuousLinearMap.id ℝ
    (rank4H2 (I := I) (M := M) g₀)
  have hdense : DenseRange ι :=
    ccToHsLin_dense (I := I) (M := M) g₀ 4 (by positivity)
  have hfun := hdense.equalizer L.continuous R.continuous (by
    funext W
    simp only [Function.comp_apply, L, R, ι, ccToHsLin_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    calc
      fullH2 (I := I) (M := M) g₀ g₀ g₁
          (fullH2 (I := I) (M := M) g₀ g₁ g₀
            (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 4 (2 : ℝ) W)) =
          fullH2 (I := I) (M := M) g₀ g₀ g₁
            (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 4 (2 : ℝ)
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 4
                (fullCoeff4 (I := I) (M := M) g₀ g₁ g₀) W)) := by
            congr 1
            exact appHs_apply_ccTensorToHs (I := I) (M := M) g₀ 4 4 2
              (fullCoeff4 (I := I) (M := M) g₀ g₁ g₀) W
      _ = CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 4 (2 : ℝ)
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 4
              (fullCoeff4 (I := I) (M := M) g₀ g₀ g₁)
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 4
                (fullCoeff4 (I := I) (M := M) g₀ g₁ g₀) W)) := by
            exact appHs_apply_ccTensorToHs (I := I) (M := M) g₀ 4 4 2
              (fullCoeff4 (I := I) (M := M) g₀ g₀ g₁)
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 4
                (fullCoeff4 (I := I) (M := M) g₀ g₁ g₀) W)
      _ = CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 4 (2 : ℝ) W := by
        rw [fullCoeff_cancel (I := I) (M := M) g₀ g₁ W])
  exact congrFun hfun U

private lemma perturbH2_eq_diff
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g₀
        (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T) =
      diffH2 (I := I) (M := M) g₀ g₁ g₀ := by
  rw [MetricPerturbation.metricPerturbationOperatorH2_apply_smoothCore (I := I) (M := M) hDim g₀ T,
    diffH2, perturbCoeff_eq_diff (I := I) (M := M) g₀ g₁ T htie]

private lemma totalH2_eq
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    1 + MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g₀
        (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T) =
      fullH2 (I := I) (M := M) g₀ g₁ g₀ := by
  rw [fullH2_decomp (I := I) (M := M) g₀ g₁ g₀,
    fullH2_self (I := I) (M := M) g₀,
    perturbH2_eq_diff (I := I) (M := M) hDim g₀ g₁ T htie]
  abel

private lemma fullH2_inverse
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (hsmall : ‖MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g₀
      (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T)‖ < 1) :
    Ring.inverse (1 + MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g₀
        (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T)) =
      fullH2 (I := I) (M := M) g₀ g₀ g₁ := by
  let B := MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g₀
    (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T)
  have hneg : ‖-B‖ < 1 := by
    simpa only [norm_neg, B] using hsmall
  have hu : IsUnit (1 + B) := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -B) hneg
    simpa only [sub_neg_eq_add] using h
  have hleft :
      fullH2 (I := I) (M := M) g₀ g₀ g₁ * (1 + B) = 1 := by
    rw [show 1 + B = fullH2 (I := I) (M := M) g₀ g₁ g₀ from by
      simpa only [B] using
        totalH2_eq (I := I) (M := M) hDim g₀ g₁ T htie]
    exact fullH2_mul (I := I) (M := M) g₀ g₁
  have hgeom :
      fullH2 (I := I) (M := M) g₀ g₀ g₁ =
        Ring.inverse (1 + B) := by
    calc
      fullH2 (I := I) (M := M) g₀ g₀ g₁ =
          fullH2 (I := I) (M := M) g₀ g₀ g₁ * 1 :=
        (mul_one _).symm
      _ = fullH2 (I := I) (M := M) g₀ g₀ g₁ *
          ((1 + B) * Ring.inverse (1 + B)) := by
            rw [Ring.mul_inverse_cancel (1 + B) hu]
      _ = (fullH2 (I := I) (M := M) g₀ g₀ g₁ * (1 + B)) *
          Ring.inverse (1 + B) := by
            rw [mul_assoc]
      _ = Ring.inverse (1 + B) := by
        rw [hleft, one_mul]
  simpa only [B] using hgeom.symm

theorem inverseMetricPerturbationCorrectionH2_apply_smoothCore
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (hsmall : ‖MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g₀
      (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T)‖ < 1) :
    MetricPerturbation.inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g₀
        (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T) =
      appHs (I := I) (M := M) g₀ 4 4 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) := by
  change MetricPerturbation.inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g₀
      (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T) =
    diffH2 (I := I) (M := M) g₀ g₀ g₁
  rw [MetricPerturbation.inverseMetricPerturbationCorrectionH2,
    fullH2_inverse (I := I) (M := M) hDim g₀ g₁ T htie hsmall,
    fullH2_sub_one (I := I) (M := M) g₀ g₀ g₁]

theorem lowRegularityPrincipalOperatorH2_apply_smoothCore
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (hsmall : ‖MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g₀
      (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T)‖ < 1) :
    lowRegularityPrincipalOperatorH2 (I := I) (M := M) g₀
        (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T) =
      principalCometricOperatorH2 (I := I) (M := M) g₀ g₁ := by
  apply ContinuousLinearMap.ext
  intro U
  let ι := ccToHsLin (I := I) (M := M) g₀ 2 (4 : ℝ)
  have hdense : DenseRange ι :=
    ccToHsLin_dense (I := I) (M := M) g₀ 2 (by positivity)
  have hfun := hdense.equalizer
    (lowRegularityPrincipalOperatorH2 (I := I) (M := M) g₀
      (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T)).continuous
    (principalCometricOperatorH2 (I := I) (M := M) g₀ g₁).continuous (by
      funext W
      simp only [Function.comp_apply, ι, ccToHsLin_apply]
      calc
        lowRegularityPrincipalOperatorH2 (I := I) (M := M) g₀
            (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T)
            (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (4 : ℝ) W) =
            cometricDoubleTraceH2 (I := I) (M := M) g₀
              (MetricPerturbation.inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g₀
                (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T)
                (secondCovariantDerivativeH4ToH2 (I := I) (M := M) g₀
                  (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (4 : ℝ) W))) := by
                    rfl
        _ = cometricDoubleTraceH2 (I := I) (M := M) g₀
              (appHs (I := I) (M := M) g₀ 4 4 2
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
                  (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))
                (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 4 (2 : ℝ)
                  (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 W))) := by
                    rw [secondCovariantDerivativeH4ToH2_apply_ccTensorToHs (I := I) (M := M) g₀ W,
                      inverseMetricPerturbationCorrectionH2_apply_smoothCore (I := I) (M := M)
                        hDim g₀ g₁ T htie hsmall]
        _ = cometricDoubleTraceH2 (I := I) (M := M) g₀
              (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 4 (2 : ℝ)
                (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 4
                  (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
                    (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))
                  (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 W))) := by
                    congr 1
                    exact appHs_apply_ccTensorToHs (I := I) (M := M) g₀ 4 4 2
                      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
                        (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))
                      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 W)
        _ = CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ)
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
                (cometricDoubleTraceField (I := I) g₀ 2)
                (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 4
                  (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
                    (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))
                  (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 W))) := by
                    exact cometricDoubleTraceH2_apply_ccTensorToHs (I := I) (M := M) g₀ _
        _ = CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ)
              (PrincipalCometric.deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ W) := by
                    congr 1
                    rw [PrincipalCometric.deTurckPrincipalCometricTerm,
                      PrincipalCometric.deTurckPrincipalCometricCoeff_eq_operatorFieldComposition_doubleTrace_slotInsertEndo]
                    change OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
                        (cometricDoubleTraceField (I := I) g₀ 2)
                        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 4
                          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
                            (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))
                          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 W)) = _
                    exact OperatorField.operatorFieldApply_assoc (I := I) (M := M) g₀ 4 4 2 _ _ _
        _ = principalCometricOperatorH2 (I := I) (M := M) g₀ g₁
              (CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (4 : ℝ) W) := by
                    exact
                      (principalCometricOperatorH2_apply_smoothCore (I := I) (M := M)
                        hDim g₀ g₁ W).symm)
  exact congrFun hfun U

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator

end
