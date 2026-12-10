module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.PointwiseBounds
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.ConnectionCommutator
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.RicciContraction
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.SharpGradientKoszul
public import DifferentialGeometry.Geometry.Operator.Curvature.MonomialContraction
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.InverseMetricQuadraticResidual
import all DifferentialGeometry.Geometry.Connection.TensorNabla.Curvature.Tensor0S
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E


section NormedBackgroundDifferenceRemainderField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def backgroundRicciCommutatorDiffDecompositionRemainderField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
      (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
        - CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)
      (ccInputSlotSwapField (I := I) (M := M) g₀)
    + (1 / 2 : ℝ) • ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁
        (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁)
    - ricciContractionRemainderField (I := I) (M := M) g₀ g₁
        (metricDifferenceCcTensor (I := I) (M := M) g₀ g₁)

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem bgRDiffDecompositionRemainderField_self (g₀ : SmoothRiemannianMetric I M) :
    backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g₀ g₀ = 0 := by
  rw [backgroundRicciCommutatorDiffDecompositionRemainderField, metricDifferenceCcTensor_self, sub_self,
    OperatorField.operatorFieldComposition_zero_left, ricciCovariantTermSharpGradKoszulResidualField_zero_weight,
    ricciContractionRemainderField_zero_weight, smul_zero, add_zero, sub_zero]

end NormedBackgroundDifferenceRemainderField

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma inner_ext_vec (g : SmoothRiemannianMetric I M) (x : M) {a b : TangentSpace I x}
    (h : ∀ z : TangentSpace I x, g.inner x a z = g.inner x b z) : a = b := by
  apply (DifferentialGeometry.Geometry.Metric.metricFlatMap (I := I) g x).injective
  apply LinearMap.ext
  intro z
  rw [DifferentialGeometry.Geometry.Metric.metricFlatMap_apply, DifferentialGeometry.Geometry.Metric.metricFlatMap_apply]
  exact h z

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_slotSwapFib_pair (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (u w : E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (inputSlotSwapFib (I := I) (M := M) x D) ![u, w] =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D ![w, u] := by
  rw [slotSwapFib_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_smul_local (g : SmoothRiemannianMetric I M) (s : ℕ) (c : ℝ)
    (A : SmoothCcTensor g 0 s) (x : M) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s (c • A) x =
      c • Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s A x := by
  simp only [Tensor.CovGrad.UnitModel.unitModel]
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma inverseMetricSharpKoszul_eq_connectionDifference (g₀ g₁ : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    inverseMetricSharpFib (I := I) g₁ x
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (X x) := by
  apply inner_ext_vec (I := I) (M := M) g₁ x
  intro z
  rw [inverseMetricSharpFib_inner (I := I) g₁ x _ z, cotangentToDualLinear_apply,
    Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec_dual_apply (I := I) (M := M) g₀ g₁ X Y x z]

lemma update_fin_two_zero {F : Type*} (a b z : F) :
    Function.update ![a, b] 0 z = ![z, b] := by
  funext k
  fin_cases k <;> simp [Function.update]

lemma update_fin_two_one {F : Type*} (a b z : F) :
    Function.update ![a, b] 1 z = ![a, z] := by
  funext k
  fin_cases k <;> simp [Function.update]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma eq_of_apply_unitZeroSec_eq {s : ℕ} {x : M}
    {φ ψ : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace s I x}
    (h : φ (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) = ψ (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) :
    φ = ψ := by
  classical
  ext D
  rw [zeroTensor_eq_smul_unit (I := I) (M := M) x D, map_smul, map_smul, h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma toSection_eq_unitScalarRSLift_apply_unitZeroSec (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (x : M) :
    (P.toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x) =
      unitScalarRSLift (I := I) (M := M) x
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          P.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) := by
  have h : (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      P.toSection x) =
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        unitScalarRSLift (I := I) (M := M) x
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from P.toSection x)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))) := by
    apply eq_of_apply_unitZeroSec_eq (I := I) (M := M)
    rw [unitScalarRSLift_apply_unit]
  exact h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma secondCovGrad_pair_antisym (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    {X Y : Π b : M, TangentSpace I b}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (x : M) (c d : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P) x
        ![X x, Y x, c, d]
      - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P) x
          ![Y x, X x, c, d] =
    -(smoothCcTensorBilinForm (I := I) g₀ P x (riemannOp (leviCivitaConnection (I := I) g₀) x (X x) (Y x) c) d
      + smoothCcTensorBilinForm (I := I) g₀ P x c
        (riemannOp (leviCivitaConnection (I := I) g₀) x (X x) (Y x) d)) := by
  classical
  have hiteratedCovGrad : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P =
      CovariantGradient.covGrad (I := I) (M := M) g₀ 0 (2 + 1) (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 P) := rfl
  have hconsXY : (![X x, Y x, c, d] : Fin 4 → TangentSpace I x) =
      Fin.cons (X x) (Fin.cons (Y x) ![c, d]) := by
    funext i
    fin_cases i <;> rfl
  have hconsYX : (![Y x, X x, c, d] : Fin 4 → TangentSpace I x) =
      Fin.cons (Y x) (Fin.cons (X x) ![c, d]) := by
    funext i
    fin_cases i <;> rfl
  have hXY := tensorSecondCovDeriv_eq_covGrad_succ_twoSlotEval (I := I) (M := M)
    g₀ 2 P hX hY x ![c, d]
  have hYX := tensorSecondCovDeriv_eq_covGrad_succ_twoSlotEval (I := I) (M := M)
    g₀ 2 P hY hX x ![c, d]
  have hUM : ∀ v : Fin 4 → TangentSpace I x,
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P) x
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (2 + 1 + 1) I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 (2 + 1)
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 P)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) v := by
    intro v
    rw [Tensor.CovGrad.UnitModel.unitModel, hiteratedCovGrad]
    rfl
  with_unfolding_all
    change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P) x
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((![X x, Y x, c, d] : Fin 4 → TangentSpace I x) i))
        - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P) x
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((![Y x, X x, c, d] : Fin 4 → TangentSpace I x) i)) = _
  rw [hUM ![X x, Y x, c, d], hUM ![Y x, X x, c, d], hconsXY, hconsYX, hXY, hYX]
  have hdiff : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        tensorSecondCovDeriv (I := I) g₀ 0 2 X Y (fun y : M => P.toSection y) x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) ![c, d]
      - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          tensorSecondCovDeriv (I := I) g₀ 0 2 Y X (fun y : M => P.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) ![c, d]
      = DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          riemannOp (tensorCov (I := I) g₀ 0 2) x (X x) (Y x)
            ((P.toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) ![c, d] := by
    rw [← tensorSecondCovDeriv_antisymm_eq_riemannOp (I := I) g₀ 0 2 hX hY
      P.toSection.contMDiff]
    rw [show (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (tensorSecondCovDeriv (I := I) g₀ 0 2 X Y (fun y : M => P.toSection y) x -
          tensorSecondCovDeriv (I := I) g₀ 0 2 Y X (fun y : M => P.toSection y) x)) =
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        tensorSecondCovDeriv (I := I) g₀ 0 2 X Y (fun y : M => P.toSection y) x) -
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        tensorSecondCovDeriv (I := I) g₀ 0 2 Y X (fun y : M => P.toSection y) x) from rfl]
    rw [sub_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_sub]
  rw [hdiff]
  rw [show ((P.toSection x : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 2 I x)) =
      unitScalarRSLift (I := I) (M := M) x
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          P.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) from
    toSection_eq_unitScalarRSLift_apply_unitZeroSec (I := I) (M := M) g₀ P x]
  rw [riemannOp_tensorCov_unitScalarRSLift_unitEval (I := I) (M := M) g₀ 2 x (X x) (Y x)
    ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      P.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))]
  set Xb : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨fun b => X b, hX⟩ with hXb_def
  set Yb : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨fun b => Y b, hY⟩ with hYb_def
  set AP : Π y : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I y := fun y =>
    (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I y from
      P.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) with hAP_def
  have hAP_smooth : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) y (AP y)) := by
    exact ContMDiff.clm_bundle_apply (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞))
      (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E) (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
      (E₁ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I z)
      (E₂ := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z)
      (IM := I) (IB := I) (b := id)
      (ϕ := fun y : M =>
        (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I y from P.toSection y))
      (v := fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)
      P.toSection.contMDiff (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)).contMDiff
  have hop : riemannOp (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2
        (leviCivitaConnection (I := I) g₀)) x (X x) (Y x) (AP x) =
      riemannSec (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀))
        (fun b => Xb b) (fun b => Yb b) AP x :=
    riemannOp_apply_smooth
      (cov := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀))
      hX hY hAP_smooth
  rw [show ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from P.toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) = AP x from rfl]
  rw [hop]
  have hsec := riemannSec_tensor0SCov_apply_eval (I := I) (M := M) g₀ 2 Xb Yb AP hAP_smooth x ![c, d]
  rw [hsec]
  rw [Fin.sum_univ_two]
  rw [show (![c, d] : Fin 2 → TangentSpace I x) 0 = c from rfl,
    show (![c, d] : Fin 2 → TangentSpace I x) 1 = d from rfl,
    update_fin_two_zero, update_fin_two_one]
  have hbase : ∀ u : TangentSpace I x,
      baseSlotCurv (I := I) g₀ Xb Yb x u =
        riemannOp (leviCivitaConnection (I := I) g₀) x (X x) (Y x) u := by
    intro u
    rw [baseSlotCurv]
    have hu := riemannOp_apply_smooth (cov := leviCivitaConnection (I := I) g₀)
      (X := fun b => Xb b) (Y := fun b => Yb b)
      (Z := fun b => smoothExtensionTangent (I := I) x u b) (x := x)
      hX hY (smoothExtensionTangent_contMDiff (I := I) x u)
    beta_reduce at hu
    rw [smoothExtensionTangent_eq (I := I) x u] at hu
    exact hu.symm
  rw [hbase c, hbase d]
  have hAPeval : ∀ (m : Fin 2 → TangentSpace I x),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (AP x) m =
        smoothCcTensorBilinForm (I := I) g₀ P x (m 0) (m 1) := by
    intro m
    have hcc : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 P x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)] =
        smoothCcTensorBilinForm (I := I) g₀ P x (m 0) (m 1) := by
      exact CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀ P x (m 0) (m 1)
    change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 P x
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) = _
    rw [show (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)] from
      funext (fun i => by fin_cases i <;> rfl)]
    exact hcc
  rw [hAPeval ![riemannOp (leviCivitaConnection (I := I) g₀) x (X x) (Y x) c, d],
    hAPeval ![c, riemannOp (leviCivitaConnection (I := I) g₀) x (X x) (Y x) d]]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma ccTensorBilinSymm_eq_of_symm (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ P x v w = smoothCcTensorBilinForm (I := I) g₀ P x w v)
    (x : M) (v w : TangentSpace I x) :
    TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ P x v w = smoothCcTensorBilinForm (I := I) g₀ P x v w := by
  rw [TensorHilbertSobolev.ccTensorBilinSymm_apply, ← hPsymm x v w]
  ring

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma backgroundRiemann_skew_pointwise (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ P y v w)
    (hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ P x v w = smoothCcTensorBilinForm (I := I) g₀ P x w v)
    (x : M) (u p q z : TangentSpace I x) :
    g₁.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x u p q) z =
      - g₁.inner x q (riemannOp (leviCivitaConnection (I := I) g₀) x u p z)
        + (smoothCcTensorBilinForm (I := I) g₀ P x q (riemannOp (leviCivitaConnection (I := I) g₀) x u p z)
          + smoothCcTensorBilinForm (I := I) g₀ P x (riemannOp (leviCivitaConnection (I := I) g₀) x u p q)
            z) := by
  have hskew := riemannOp_metric_skew (I := I) g₀ x u p q z
  have h1 := htie x (riemannOp (leviCivitaConnection (I := I) g₀) x u p q) z
  have h2 := htie x q (riemannOp (leviCivitaConnection (I := I) g₀) x u p z)
  rw [ccTensorBilinSymm_eq_of_symm (I := I) (M := M) g₀ P hPsymm] at h1 h2
  have hg : g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x u p q) z =
      - g₀.inner x q (riemannOp (leviCivitaConnection (I := I) g₀) x u p z) := by
    linarith [hskew]
  rw [h1, hg]
  have h2' : g₀.inner x q (riemannOp (leviCivitaConnection (I := I) g₀) x u p z) =
      g₁.inner x q (riemannOp (leviCivitaConnection (I := I) g₀) x u p z)
        - smoothCcTensorBilinForm (I := I) g₀ P x q
          (riemannOp (leviCivitaConnection (I := I) g₀) x u p z) := by
    rw [h2]; ring
  rw [h2']
  ring

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensor0S_toModel_secondSlot_orthoFrame_sum (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) (p omv : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x omv] =
      ∑ b : Fin (Module.finrank ℝ E),
        g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x) *
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x)] := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  have hexp : omv = ∑ b : Fin (Module.finrank ℝ E),
      g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x) •
        smoothOrthoFrame (I := I) g₁ x b x :=
    TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.orthoFrame_expansion_at_center (I := I) (M := M) g₁ x omv
  have hexpE : e omv = ∑ b : Fin (Module.finrank ℝ E),
      g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x) •
        e (smoothOrthoFrame (I := I) g₁ x b x) := by
    have h := congrArg e hexp
    rw [map_sum] at h
    simpa only [map_smul] using h
  have hkey : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
      (Function.update (![e p, e p] : Fin 2 → E) 1
        (∑ b : Fin (Module.finrank ℝ E),
          g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x) •
            e (smoothOrthoFrame (I := I) g₁ x b x))) =
      ∑ b : Fin (Module.finrank ℝ E),
        g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x) *
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            ![e p, e (smoothOrthoFrame (I := I) g₁ x b x)] := by
    have hsum : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        (Function.update (![e p, e p] : Fin 2 → E) 1
          (∑ b : Fin (Module.finrank ℝ E),
            g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x) •
              e (smoothOrthoFrame (I := I) g₁ x b x))) =
        ∑ b : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            (Function.update (![e p, e p] : Fin 2 → E) 1
              (g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x) •
                e (smoothOrthoFrame (I := I) g₁ x b x))) :=
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D).toMultilinearMap.map_update_sum
        Finset.univ 1 (fun b => g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x) •
          e (smoothOrthoFrame (I := I) g₁ x b x))
        (![e p, e p] : Fin 2 → E)
    rw [hsum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hsm : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        (Function.update (![e p, e p] : Fin 2 → E) 1
          (g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x) •
            e (smoothOrthoFrame (I := I) g₁ x b x))) =
        g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x) •
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            (Function.update (![e p, e p] : Fin 2 → E) 1
              (e (smoothOrthoFrame (I := I) g₁ x b x))) :=
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D).toMultilinearMap.map_update_smul
        (![e p, e p] : Fin 2 → E) 1
        (g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x))
        (e (smoothOrthoFrame (I := I) g₁ x b x))
    rw [hsm, update_fin_two_one, smul_eq_mul]
  have hfinal : (![e p, e omv] : Fin 2 → E) =
      Function.update (![e p, e p] : Fin 2 → E) 1
        (∑ b : Fin (Module.finrank ℝ E),
          g₁.inner x omv (smoothOrthoFrame (I := I) g₁ x b x) •
            e (smoothOrthoFrame (I := I) g₁ x b x)) := by
    rw [update_fin_two_one, hexpE]
  rw [hfinal, hkey]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma ricciOrderZero_core_pointwise (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ P y v w)
    (Xs As Bs : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (z : TangentSpace I x) :
    g₁.inner x (riemannOp (leviCivitaConnection (I := I) g₁) x (Xs x) (As x) (Bs x)) z =
      g₁.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x (Xs x) (As x) (Bs x)) z
      + (1 / 2 : ℝ) *
          (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ P)) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Xs x),
                tangentSpaceModelContinuousLinearEquiv (I := I) x (As x),
                tangentSpaceModelContinuousLinearEquiv (I := I) x (Bs x),
                tangentSpaceModelContinuousLinearEquiv (I := I) x z]
            - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ P)) x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x (As x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (Xs x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (Bs x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x z]
            + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ P)) x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Xs x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (Bs x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (As x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x z]
            + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ P)) x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x (As x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x z,
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (Xs x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (Bs x)]
            - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ P)) x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Xs x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x z,
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (As x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (Bs x)]
            - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
                (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ P)) x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x (As x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (Bs x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (Xs x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x z])
      - g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Bs x) (As x))
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z (Xs x))
      + g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Bs x) (Xs x))
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z (As x)) := by
  classical
  have hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (fun b : M => Xs b)) := Xs.contMDiff
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (fun b : M => As b)) := As.contMDiff
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (fun b : M => Bs b)) := Bs.contMDiff
  have hop1 : riemannOp (leviCivitaConnection (I := I) g₁) x (Xs x) (As x) (Bs x) =
      riemannSec (leviCivitaConnection (I := I) g₁)
        (fun b : M => Xs b) (fun b : M => As b) (fun b : M => Bs b) x := by
    have h := riemannOp_apply_smooth (cov := leviCivitaConnection (I := I) g₁)
      (X := fun b : M => Xs b) (Y := fun b : M => As b) (Z := fun b : M => Bs b) (x := x)
      hX hA hB
    exact h
  have hop0 : riemannOp (leviCivitaConnection (I := I) g₀) x (Xs x) (As x) (Bs x) =
      riemannSec (leviCivitaConnection (I := I) g₀)
        (fun b : M => Xs b) (fun b : M => As b) (fun b : M => Bs b) x := by
    have h := riemannOp_apply_smooth (cov := leviCivitaConnection (I := I) g₀)
      (X := fun b : M => Xs b) (Y := fun b : M => As b) (Z := fun b : M => Bs b) (x := x)
      hX hA hB
    exact h
  have hfold := riemannSec_difference (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
    (X := fun b : M => Xs b) (Y := fun b : M => As b) (Z := fun b : M => Bs b)
    hX hA hB (leviCivitaConnection_torsion_eq_zero (I := I) g₀) x
  have hinner := congrArg (fun t : TangentSpace I x => g₁.inner x t z) hfold
  simp only [map_add, map_sub, add_apply, sub_apply]
    at hinner
  have hc1 := Tensor.CovGrad.ConnectionDifference.covDerivConnectionDifference_g1inner_eq_half_secondCovGrad_sub_connectionDifferenceSq (I := I) (M := M)
    g₀ g₁ P htie Xs Bs As x z
  have hc2 := Tensor.CovGrad.ConnectionDifference.covDerivConnectionDifference_g1inner_eq_half_secondCovGrad_sub_connectionDifferenceSq (I := I) (M := M)
    g₀ g₁ P htie As Bs Xs x z
  have hcdd1 : covDerivConnectionDifference (I := I) g₀ g₁
      (fun b : M => Xs b) (fun b : M => As b) (fun b : M => Bs b) x =
      covDerivDiff (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
        (fun b : M => Xs b) (fun b : M => As b) (fun b : M => Bs b) x := rfl
  have hcdd2 : covDerivConnectionDifference (I := I) g₀ g₁
      (fun b : M => As b) (fun b : M => Xs b) (fun b : M => Bs b) x =
      covDerivDiff (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
        (fun b : M => As b) (fun b : M => Xs b) (fun b : M => Bs b) x := rfl
  rw [hcdd1] at hc1
  rw [hcdd2] at hc2
  have hsharpz1 : inverseMetricSharpFib (I := I) g₁ x
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Xs
        ⟨smoothExtensionTangent (I := I) x z,
          smoothExtensionTangent_contMDiff (I := I) x z⟩ x) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z (Xs x) := by
    rw [inverseMetricSharpKoszul_eq_connectionDifference (I := I) (M := M) g₀ g₁ Xs
      ⟨smoothExtensionTangent (I := I) x z,
        smoothExtensionTangent_contMDiff (I := I) x z⟩ x]
    rw [show ((⟨smoothExtensionTangent (I := I) x z,
        smoothExtensionTangent_contMDiff (I := I) x z⟩ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      smoothExtensionTangent (I := I) x z x from rfl]
    rw [smoothExtensionTangent_eq (I := I) x z]
  have hsharpz2 : inverseMetricSharpFib (I := I) g₁ x
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ As
        ⟨smoothExtensionTangent (I := I) x z,
          smoothExtensionTangent_contMDiff (I := I) x z⟩ x) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z (As x) := by
    rw [inverseMetricSharpKoszul_eq_connectionDifference (I := I) (M := M) g₀ g₁ As
      ⟨smoothExtensionTangent (I := I) x z,
        smoothExtensionTangent_contMDiff (I := I) x z⟩ x]
    rw [show ((⟨smoothExtensionTangent (I := I) x z,
        smoothExtensionTangent_contMDiff (I := I) x z⟩ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      smoothExtensionTangent (I := I) x z x from rfl]
    rw [smoothExtensionTangent_eq (I := I) x z]
  have hsharpAB : inverseMetricSharpFib (I := I) g₁ x
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ As Bs x) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Bs x) (As x) :=
    inverseMetricSharpKoszul_eq_connectionDifference (I := I) (M := M) g₀ g₁ As Bs x
  have hsharpXB : inverseMetricSharpFib (I := I) g₁ x
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Xs Bs x) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Bs x) (Xs x) :=
    inverseMetricSharpKoszul_eq_connectionDifference (I := I) (M := M) g₀ g₁ Xs Bs x
  rw [hsharpz1, hsharpAB] at hc1
  rw [hsharpz2, hsharpXB] at hc2
  have hdel1 : diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
      (fun b : M => As b) (fun b : M => Bs b) x =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Bs x) (As x) := rfl
  have hdel2 : diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
      (fun b : M => Xs b) (fun b : M => Bs b) x =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Bs x) (Xs x) := rfl
  have hDelta1 : CovariantDerivative.difference (leviCivitaConnection (I := I) g₁)
      (leviCivitaConnection (I := I) g₀) x
      (diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
        (fun b : M => As b) (fun b : M => Bs b) x) ((fun b : M => Xs b) x) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Bs x) (As x)) (Xs x) := by
    rw [hdel1]
    rfl
  have hDelta2 : CovariantDerivative.difference (leviCivitaConnection (I := I) g₁)
      (leviCivitaConnection (I := I) g₀) x
      (diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
        (fun b : M => Xs b) (fun b : M => Bs b) x) ((fun b : M => As b) x) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Bs x) (Xs x)) (As x) := by
    rw [hdel2]
    rfl
  rw [hDelta1, hDelta2] at hinner
  rw [hop1, hop0]
  rw [hinner, hc1, hc2]
  have hunit (a b c d : TangentSpace I x) :
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ P)) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
            tangentSpaceModelContinuousLinearEquiv (I := I) x b,
            tangentSpaceModelContinuousLinearEquiv (I := I) x c,
            tangentSpaceModelContinuousLinearEquiv (I := I) x d] =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
          (unitEvalSection (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ P)) x)
          ![a, b, c, d] := rfl
  simp_rw [hunit]
  ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma toModel_secondSlot_neg (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (p w : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x (-w)] =
      - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  have hbase : (![e p, e (-w)] : Fin 2 → E) =
      Function.update (![e p, e w] : Fin 2 → E) 1 ((-1 : ℝ) • e w) := by
    rw [update_fin_two_one, map_neg, neg_one_smul]
  rw [hbase]
  have hsm := (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D).toMultilinearMap.map_update_smul
    (![e p, e w] : Fin 2 → E) 1 (-1 : ℝ) (e w)
  rw [show (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D)
      (Function.update (![e p, e w] : Fin 2 → E) 1 ((-1 : ℝ) • e w)) =
    (-1 : ℝ) • (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D)
      (Function.update (![e p, e w] : Fin 2 → E) 1 (e w)) from hsm]
  rw [update_fin_two_one, smul_eq_mul]
  ring

omit [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma movingTraceRow_decomposition (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ P y v w)
    (hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ P x v w = smoothCcTensorBilinForm (I := I) g₀ P x w v)
    (x : M) (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x) (u z : TangentSpace I x)
    (a : Fin (Module.finrank ℝ E)) :
    ∑ b : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          ![(smoothOrthoFrame (I := I) g₁ x a x : E),
            (smoothOrthoFrame (I := I) g₁ x b x : E)] *
        g₁.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x u
          (smoothOrthoFrame (I := I) g₁ x a x)
          (smoothOrthoFrame (I := I) g₁ x b x)) z =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          ![(smoothOrthoFrame (I := I) g₁ x a x : E),
            (riemannOp (leviCivitaConnection (I := I) g₀) x
              (smoothOrthoFrame (I := I) g₁ x a x) u z : E)] +
      ∑ b : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            ![(smoothOrthoFrame (I := I) g₁ x a x : E),
              (smoothOrthoFrame (I := I) g₁ x b x : E)] *
          (smoothCcTensorBilinForm (I := I) g₀ P x (smoothOrthoFrame (I := I) g₁ x b x)
              (riemannOp (leviCivitaConnection (I := I) g₀) x u
                (smoothOrthoFrame (I := I) g₁ x a x) z)
            + smoothCcTensorBilinForm (I := I) g₀ P x
                (riemannOp (leviCivitaConnection (I := I) g₀) x u
                  (smoothOrthoFrame (I := I) g₁ x a x)
                  (smoothOrthoFrame (I := I) g₁ x b x)) z) := by
  classical
  set Ba := smoothOrthoFrame (I := I) g₁ x a x with hBa_def
  set Rz : TangentSpace I x := riemannOp (leviCivitaConnection (I := I) g₀) x u Ba z with hRz_def
  have hstep : ∀ b : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          ![(Ba : E), (smoothOrthoFrame (I := I) g₁ x b x : E)] *
        g₁.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x u Ba
          (smoothOrthoFrame (I := I) g₁ x b x)) z =
      - (g₁.inner x Rz (smoothOrthoFrame (I := I) g₁ x b x) *
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            ![(Ba : E), (smoothOrthoFrame (I := I) g₁ x b x : E)])
        + DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            ![(Ba : E), (smoothOrthoFrame (I := I) g₁ x b x : E)] *
          (smoothCcTensorBilinForm (I := I) g₀ P x (smoothOrthoFrame (I := I) g₁ x b x) Rz
            + smoothCcTensorBilinForm (I := I) g₀ P x
                (riemannOp (leviCivitaConnection (I := I) g₀) x u Ba
                  (smoothOrthoFrame (I := I) g₁ x b x)) z) := by
    intro b
    rw [backgroundRiemann_skew_pointwise (I := I) (M := M) g₀ g₁ P htie hPsymm x u Ba
      (smoothOrthoFrame (I := I) g₁ x b x) z]
    rw [g₁.symm x (smoothOrthoFrame (I := I) g₁ x b x) Rz]
    ring
  rw [Finset.sum_congr rfl (fun b _ => hstep b)]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_neg_distrib]
  with_unfolding_all
    change -(∑ b : Fin (Module.finrank ℝ E),
        g₁.inner x Rz (smoothOrthoFrame (I := I) g₁ x b x) *
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x Ba,
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x)]) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x Ba,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (riemannOp (leviCivitaConnection (I := I) g₀) x Ba u z)]
  rw [← tensor0S_toModel_secondSlot_orthoFrame_sum (I := I) (M := M) g₁ x D Ba Rz]
  have hswap2 : riemannOp (leviCivitaConnection (I := I) g₀) x Ba u z = -Rz := by
    rw [hRz_def]
    exact riemannOp_swap (cov := leviCivitaConnection (I := I) g₀) x Ba u z
  rw [hswap2, toModel_secondSlot_neg (I := I) (M := M) x D Ba Rz]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma quadrupleContraction_decomposition (x : M) (p q c d : TangentSpace I x) :
    ((fun i => (Fin.cons (p : E) (Fin.cons (q : E) ![(c : E), (d : E)]) : Fin 4 → E)
        ((Equiv.swap (0 : Fin 4) 2) i)) = ![(c : E), (q : E), (p : E), (d : E)]) ∧
    ((fun i => (Fin.cons (p : E) (Fin.cons (q : E) ![(c : E), (d : E)]) : Fin 4 → E)
        ((Equiv.swap (1 : Fin 4) 3) i)) = ![(p : E), (d : E), (c : E), (q : E)]) ∧
    ((fun i => (Fin.cons (p : E) (Fin.cons (q : E) ![(c : E), (d : E)]) : Fin 4 → E)
        ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) i)) =
      ![(c : E), (d : E), (p : E), (q : E)]) ∧
    ((fun i => (Fin.cons (p : E) (Fin.cons (q : E) ![(c : E), (d : E)]) : Fin 4 → E)
        ((1 : Equiv.Perm (Fin 4)) i)) = ![(p : E), (q : E), (c : E), (d : E)]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · funext i
      fin_cases i <;> rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma residualKernelTerm_apply (g₀ g₁ : SmoothRiemannianMetric I M)
    (Wsec : Π b : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I b)
    (hWsec : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) b (Wsec b)))
    (G : SmoothCcTensor g₀ 0 4) (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (Curvature.curvatureActionKernelCoeffField (I := I) (M := M) g₀ g₁ Wsec hWsec
            (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
            (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1) G) x v =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Wsec x)
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x)] *
          ((1 / 2 : ℝ) *
            (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 G x
                ![v 0, tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) g₁ x b x),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) g₁ x a x), v 1]
              + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 G x
                  ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                      (smoothOrthoFrame (I := I) g₁ x a x), v 1, v 0,
                    tangentSpaceModelContinuousLinearEquiv (I := I) x
                      (smoothOrthoFrame (I := I) g₁ x b x)]
              - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 G x
                  ![v 0, v 1, tangentSpaceModelContinuousLinearEquiv (I := I) x
                      (smoothOrthoFrame (I := I) g₁ x a x),
                    tangentSpaceModelContinuousLinearEquiv (I := I) x
                      (smoothOrthoFrame (I := I) g₁ x b x)]
              - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 G x
                  ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                      (smoothOrthoFrame (I := I) g₁ x a x),
                    tangentSpaceModelContinuousLinearEquiv (I := I) x
                      (smoothOrthoFrame (I := I) g₁ x b x), v 0, v 1])) := by
  classical
  set Guv : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x :=
    (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
      G.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) with hGuv_def
  have hopen : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (Curvature.curvatureActionKernelCoeffField (I := I) (M := M) g₀ g₁ Wsec hWsec
          (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1) G) x v =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          (Curvature.curvatureActionKernelCoeffField (I := I) (M := M) g₀ g₁ Wsec hWsec
            (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
            (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1).toSection x) Guv) v := by
    rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
    rfl
  rw [hopen]
  rw [Curvature.curvatureDecompositionKernelCoeffField_toSection_eq_kernelFib_sum (I := I) (M := M)
    g₀ g₁ Wsec hWsec _ _ _ _ x]
  rw [sum_apply, ← DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModelL_apply, map_sum,
    sum_apply Finset.univ _ v]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sum_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModelL_apply,
    ← DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModelL_apply, map_sum,
    sum_apply Finset.univ _ v]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModelL_apply]
  rw [Curvature.curvatureActionKernelCLM]
  rw [smul_apply, sub_apply,
    sub_apply, add_apply,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul, smul_apply,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub, sub_apply,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub, sub_apply,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, add_apply]
  rw [Curvature.curvatureDecompositionMonomialFib_toModel, Curvature.curvatureDecompositionMonomialFib_toModel,
    Curvature.curvatureDecompositionMonomialFib_toModel, Curvature.curvatureDecompositionMonomialFib_toModel]
  have hbr : ∀ w : Fin 4 → E,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Guv w =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 G x w := fun _ => rfl
  set Ba := smoothOrthoFrame (I := I) g₁ x a x
  set Bb := smoothOrthoFrame (I := I) g₁ x b x
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  have hA : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Guv
      (fun i => (Fin.cons (e Ba) (Fin.cons (e Bb) v) : Fin 4 → E)
        ((Equiv.swap (0 : Fin 4) 2) i)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 G x ![v 0, e Bb, e Ba, v 1] := by
    rw [show (fun i => (Fin.cons (e Ba) (Fin.cons (e Bb) v) : Fin 4 → E)
        ((Equiv.swap (0 : Fin 4) 2) i)) =
      (![v 0, e Bb, e Ba, v 1] : Fin 4 → E) from by
        funext i
        fin_cases i <;> rfl]
    exact hbr ![v 0, e Bb, e Ba, v 1]
  have hB : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Guv
      (fun i => (Fin.cons (e Ba) (Fin.cons (e Bb) v) : Fin 4 → E)
        ((Equiv.swap (1 : Fin 4) 3) i)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 G x ![e Ba, v 1, v 0, e Bb] := by
    rw [show (fun i => (Fin.cons (e Ba) (Fin.cons (e Bb) v) : Fin 4 → E)
        ((Equiv.swap (1 : Fin 4) 3) i)) =
      (![e Ba, v 1, v 0, e Bb] : Fin 4 → E) from by
        funext i
        fin_cases i <;> rfl]
    exact hbr ![e Ba, v 1, v 0, e Bb]
  have hC : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Guv
      (fun i => (Fin.cons (e Ba) (Fin.cons (e Bb) v) : Fin 4 → E)
        ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) i)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 G x ![v 0, v 1, e Ba, e Bb] := by
    rw [show (fun i => (Fin.cons (e Ba) (Fin.cons (e Bb) v) : Fin 4 → E)
        ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) i)) =
      (![v 0, v 1, e Ba, e Bb] : Fin 4 → E) from by
        funext i
        fin_cases i <;> rfl]
    exact hbr ![v 0, v 1, e Ba, e Bb]
  have hD : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Guv
      (fun i => (Fin.cons (e Ba) (Fin.cons (e Bb) v) : Fin 4 → E)
        ((1 : Equiv.Perm (Fin 4)) i)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 G x ![e Ba, e Bb, v 0, v 1] := by
    rw [show (fun i => (Fin.cons (e Ba) (Fin.cons (e Bb) v) : Fin 4 → E)
        ((1 : Equiv.Perm (Fin 4)) i)) =
      (![e Ba, e Bb, v 0, v 1] : Fin 4 → E) from by
        funext i
        fin_cases i <;> rfl]
    exact hbr ![e Ba, e Bb, v 0, v 1]
  rw [hA, hB, hC, hD]
  rw [smul_eq_mul]
  dsimp only [e]
  simp only [tangentSpaceModelContinuousLinearEquiv_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma donorWeight_apply (g₀ : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g₀ 0 2) (x : M) (p q : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 W x
        (fun j : Fin 2 => if j = 0 then p else q) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) ![(p : E), (q : E)] := by
  with_unfolding_all
    change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 W x
        (fun j : Fin 2 => if j = 0 then
          tangentSpaceModelContinuousLinearEquiv (I := I) x p
        else tangentSpaceModelContinuousLinearEquiv (I := I) x q) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x q]
  rw [show (fun j : Fin 2 => if j = 0 then
      tangentSpaceModelContinuousLinearEquiv (I := I) x p
    else tangentSpaceModelContinuousLinearEquiv (I := I) x q) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
        tangentSpaceModelContinuousLinearEquiv (I := I) x q] from
    funext (fun j => by fin_cases j <;> rfl)]
  rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma swappedBackgroundCurvature_apply (g₀ g₁ : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g₀ 0 2) (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
              - CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)
            (ccInputSlotSwapField (I := I) (M := M) g₀)) W) x v =
      (∑ c : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
                DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
              W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
            ![(smoothOrthoFrame (I := I) g₁ x c x : E),
              (riemannOp (leviCivitaConnection (I := I) g₀) x
                (smoothOrthoFrame (I := I) g₁ x c x) (v 0) (v 1) : E)])
      - (∑ c : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
                DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
              W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
            ![(smoothOrthoFrame (I := I) g₀ x c x : E),
              (riemannOp (leviCivitaConnection (I := I) g₀) x
                (smoothOrthoFrame (I := I) g₀ x c x) (v 0) (v 1) : E)]) := by
  classical
  set Wuv : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
    (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) with hWuv_def
  have hopen : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
          (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
            - CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)
          (ccInputSlotSwapField (I := I) (M := M) g₀)) W) x v =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          ((CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
            - CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)).toSection x)
          (inputSlotSwapFib (I := I) (M := M) x Wuv)) v := by
    rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
    rfl
  rw [hopen]
  have hsub : ((CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
      - CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)).toSection x =
      (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁).toSection x
      - (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀).toSection x := by
    rw [SmoothCcTensor.toSection_sub]
    rfl
  rw [hsub]
  rw [show (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x →L[ℝ]
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      ((CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁).toSection x
        - (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀).toSection x)) =
    (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁).toSection x)
    - (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀).toSection x) from rfl]
  rw [sub_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub,
    sub_apply _ _ v]
  congr 1
  · rw [show (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁).toSection x)
        (inputSlotSwapFib (I := I) (M := M) x Wuv) =
      CovariantJetDecomposition.CorrectionFields.backgroundRiemannBiContrFib (I := I) g₀ g₁ x (inputSlotSwapFib (I := I) (M := M) x Wuv) from
        rfl]
    rw [show CovariantJetDecomposition.CorrectionFields.backgroundRiemannBiContrFib (I := I) g₀ g₁ x =
      CovariantJetDecomposition.CorrectionFields.backgroundRiemannBiContrFibFixedFrame (I := I) g₀ (smoothOrthoFrame (I := I) g₁ x) x from rfl]
    rw [CovariantJetDecomposition.CorrectionFields.backgroundRiemannBiContrFibFixedFrame_toModel]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    exact toModel_slotSwapFib_pair (I := I) (M := M) x Wuv _ _
  · rw [show (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀).toSection x)
        (inputSlotSwapFib (I := I) (M := M) x Wuv) =
      CovariantJetDecomposition.CorrectionFields.backgroundRiemannBiContrFib (I := I) g₀ g₀ x (inputSlotSwapFib (I := I) (M := M) x Wuv) from
        rfl]
    rw [show CovariantJetDecomposition.CorrectionFields.backgroundRiemannBiContrFib (I := I) g₀ g₀ x =
      CovariantJetDecomposition.CorrectionFields.backgroundRiemannBiContrFibFixedFrame (I := I) g₀ (smoothOrthoFrame (I := I) g₀ x) x from rfl]
    rw [CovariantJetDecomposition.CorrectionFields.backgroundRiemannBiContrFibFixedFrame_toModel]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    exact toModel_slotSwapFib_pair (I := I) (M := M) x Wuv _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_smul_apply_local (g : SmoothRiemannianMetric I M) (s : ℕ) (c : ℝ)
    (A : SmoothCcTensor g 0 s) (x : M) (v : Fin s → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s (c • A) x v =
      c * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s A x v := by
  rw [unitModel_smul_local, smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma unitModel_sub_apply (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : SmoothCcTensor g 0 s) (x : M) (v : Fin s → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s (A - B) x v =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s A x v - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g s B x v := by
  rw [Tensor.CovGrad.unitModel_sub, sub_apply]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma sharpRaisedKoszulVec_eq_connectionDifference (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ P y v w)
    (hccTensor02Symm : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P = P)
    (x : M) (u ζ : TangentSpace I x) :
    sharpRaisedKoszulVec (I := I) g₀ g₁ P x u ζ =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u ζ := by
  apply inner_ext_vec (I := I) (M := M) g₁ x
  intro z
  rw [sharpRaisedKoszulVec,
    DifferentialGeometry.Geometry.Metric.inner_metricSharp (I := I) g₁ x _ z,
    PalatiniDecomposition.linearizedKoszulCovec_apply,
    Tensor.CovGrad.ConnectionDifference.connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm (I := I) g₀ g₁ P htie x u ζ z, hccTensor02Symm]
  have hunit (a b c : TangentSpace I x) :
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 P) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
            tangentSpaceModelContinuousLinearEquiv (I := I) x b,
            tangentSpaceModelContinuousLinearEquiv (I := I) x c] =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
          (unitEvalSection (I := I) (M := M) g₀ 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 P) x) ![a, b, c] := rfl
  rw [hunit ζ u z, hunit u ζ z, hunit z ζ u]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma connectionDifference_quadratic_kernel_split (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ P y v w)
    (hccTensor02Symm : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P = P)
    (x : M) (p q v0 v1 : TangentSpace I x) :
    - g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q p)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v1 v0)
      + g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q v0)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v1 p) =
    connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x p q v0 v1
      + sharpGradKoszulKernelBilin (I := I) g₀ g₁ P x p q v0 v1 := by
  rw [connectionDifferenceIteratedCommutatorKernel_apply, sharpGradKoszulKernelBilin_apply]
  rw [sharpRaisedKoszulVec_eq_connectionDifference (I := I) (M := M) g₀ g₁ P htie hccTensor02Symm x q v0,
    sharpRaisedKoszulVec_eq_connectionDifference (I := I) (M := M) g₀ g₁ P htie hccTensor02Symm x q p]
  rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q v0) p =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q v0) from
    DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) g₁ g₀ x _ p]
  rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q p) v0 =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v0
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q p) from
    DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) g₁ g₀ x _ v0]
  rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v1 v0 =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v0 v1 from
    DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) g₁ g₀ x v1 v0]
  rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v1 p =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v1 from
    DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) g₁ g₀ x v1 p]
  ring

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma connectionDifferenceAACommCoeffField_apply (g₀ g₁ : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g₀ 0 2) (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
          (ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁) W) x v =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
                DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
              W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
            ![(smoothOrthoFrame (I := I) g₁ x a x : E),
              (smoothOrthoFrame (I := I) g₁ x b x : E)] *
          connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x
            (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
            (v 0) (v 1) := by
  rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
        (ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁) W) x =
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀ g₁ x
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) from by
    rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
    rfl]
  rw [connectionDifferenceIteratedCommutatorBicontraction_toModel]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma sharpGradKoszulResidualField_apply (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (W : SmoothCcTensor g₀ 0 2) (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
          (ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁ P) W) x v =
      (2 : ℝ) * ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
                DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
              W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
            ![(smoothOrthoFrame (I := I) g₁ x a x : E),
              (smoothOrthoFrame (I := I) g₁ x b x : E)] *
          sharpGradKoszulKernelBilin (I := I) g₀ g₁ P x
            (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
            (v 0) (v 1) := by
  rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
        (ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁ P) W) x =
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (sharpGradKoszulBiContrFib (I := I) g₀ g₁ P x
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) from by
    rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
    rfl]
  rw [sharpGradKoszulBiContrFib, sharpGradKoszulBiContrFibFixedFrame_toModel]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma ricciContractionRemainderField_apply (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (W : SmoothCcTensor g₀ 0 2) (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
          (ricciContractionRemainderField (I := I) (M := M) g₀ g₁ P) W) x v =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
                DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
              W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
            ![(smoothOrthoFrame (I := I) g₁ x a x : E),
              (smoothOrthoFrame (I := I) g₁ x b x : E)] *
          ricciContractionKernelBilin (I := I) g₀ P x
            (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
            (v 0) (v 1) := by
  rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
        (ricciContractionRemainderField (I := I) (M := M) g₀ g₁ P) W) x =
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
      (ricciContractionBiContrFib (I := I) g₀ g₁ P x
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) from by
    rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
    rfl]
  rw [ricciContractionBiContrFib, ricciContractionBiContrFibFixedFrame_toModel]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma metric_eq_self_add_zero_symm (g₀ : SmoothRiemannianMetric I M) :
    ∀ (y : M) (v w : TangentSpace I y),
      g₀.inner y v w = g₀.inner y v w +
        TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) y v w := by
  intro y v w
  rw [TensorHilbertSobolev.ccTensorBilinSymm_apply, ccTensorBilin_zero, ccTensorBilin_zero]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma smoothCcTensorBilinForm_zero_symm (g₀ : SmoothRiemannianMetric I M) :
    ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) x v w =
        smoothCcTensorBilinForm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) x w v := by
  intro x v w
  rw [ccTensorBilin_zero, ccTensorBilin_zero]

private lemma residualCoefficient_scalar_fold
    (r r₀ d₁ d₂ d₃ d₄ d₅ d₆ q₁ q₂ a s : ℝ)
    (h : r = r₀ + (1 / 2 : ℝ) * (d₁ - d₂ + d₃ + d₄ - d₅ - d₆) - q₁ + q₂)
    (hq : -q₁ + q₂ = a + s) :
    r = r₀ + (1 / 2 : ℝ) * (d₁ - d₂)
      + (1 / 2 : ℝ) * (d₃ + d₄ - d₅ - d₆) + (a + s) := by
  linarith only [h, hq]

private lemma residualCoefficient_scalar_balance (r₁ r₀ c h a s : ℝ) :
    (1 / 2 : ℝ) * (2 * (r₁ + (-2 : ℝ) * c + c + h + (a + s)) - 2 * r₀) =
      a + (r₁ - r₀ + (1 / 2 : ℝ) * (2 * s) - c) + h := by
  ring

private lemma residualCoefficient_sum_fold {ι : Type*} [Fintype ι]
    (f b c k a s : ι → ι → ℝ)
    (h : ∀ i j, f i j = b i j + c i j + k i j + (a i j + s i j)) :
    (∑ i, ∑ j, f i j) = (∑ i, ∑ j, b i j) + (∑ i, ∑ j, c i j)
      + (∑ i, ∑ j, k i j) + ((∑ i, ∑ j, a i j) + (∑ i, ∑ j, s i j)) := by
  classical
  have hsum := Finset.sum_congr rfl
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset ι)) => h i j))
  simpa only [Finset.sum_add_distrib] using hsum

private lemma residualCoefficient_sum_rows {ι : Type*} [Fintype ι]
    (f a b : ι → ℝ) (h : ∀ i, f i = a i + b i) :
    (∑ i, f i) = (∑ i, a i) + (∑ i, b i) := by
  classical
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset ι)) => h i)
  simpa only [Finset.sum_add_distrib] using hsum

private lemma residualCoefficient_sum_scale {ι : Type*} [Fintype ι]
    (c : ℝ) (f g : ι → ι → ℝ) (h : ∀ i j, f i j = c * g i j) :
    (∑ i, ∑ j, f i j) = c * (∑ i, ∑ j, g i j) := by
  classical
  have hsum := Finset.sum_congr rfl
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset ι)) => h i j))
  simpa only [← Finset.mul_sum] using hsum

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma residualCoefficient_combination_apply (g₀ : SmoothRiemannianMetric I M)
    (A B C D : SmoothCcTensor g₀ 2 2) (W : SmoothCcTensor g₀ 0 2)
    (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
          (A + (B + (1 / 2 : ℝ) • C - D)) W) x v =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
          (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 A W) x v +
        (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 B W) x v
          + (1 / 2 : ℝ) * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 C W) x v
          - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
              (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 D W) x v) := by
  rw [OperatorField.Basic.Spectral.operatorFieldApplication_add_left (I := I) (M := M) g₀ 2 2,
    OperatorField.Basic.Spectral.operatorFieldApplication_sub_left (I := I) (M := M) g₀ 2 2,
    OperatorField.Basic.Spectral.operatorFieldApplication_add_left (I := I) (M := M) g₀ 2 2,
    OperatorField.Basic.Spectral.operatorFieldApplication_smul_left (I := I) (M := M) g₀ 2 2]
  rw [Tensor.CovGrad.unitModel_add (I := I) (M := M) g₀ 2, add_apply,
    Tensor.CovGrad.unitModel_sub (I := I) (M := M) g₀ 2, sub_apply,
    Tensor.CovGrad.unitModel_add (I := I) (M := M) g₀ 2, add_apply,
    unitModel_smul_apply_local (I := I) (M := M) g₀ 2]

omit [SigmaCompactSpace M] in
theorem ricci_curvature_coefficient_difference_apply_eq_residual_add_hessian
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ P y v w)
    (hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ P x v w = smoothCcTensorBilinForm (I := I) g₀ P x w v)
    (W : SmoothCcTensor g₀ 0 2) :
    (1 / 2 : ℝ) •
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁) W
          - OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀) W) =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
          (ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁
            + (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
                  (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
                    - CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)
                  (ccInputSlotSwapField (I := I) (M := M) g₀)
                + (1 / 2 : ℝ) •
                    ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁ P
                - ricciContractionRemainderField (I := I) (M := M) g₀ g₁ P)) W
        + OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
            (Curvature.curvatureActionKernelCoeffField (I := I) (M := M) g₀ g₁
              (ccTensorUnitValueSection (I := I) (M := M) g₀ W)
              (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ W)
              (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
              (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1)
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P) := by
  classical
  have hccTensor02Symm : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P = P :=
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g₀ P hPsymm
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀ (fun x => ?_)
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  rw [unitModel_smul_apply_local (I := I) (M := M) g₀ 2 (1 / 2 : ℝ) _ x v,
    unitModel_sub_apply (I := I) (M := M) g₀ 2 _ _ x v]
  rw [Tensor.CovGrad.unitModel_add (I := I) (M := M) g₀ 2 _ _ x, add_apply,
    residualCoefficient_combination_apply (I := I) (M := M) g₀]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff_operatorFieldApplication_eq (I := I) (M := M) g₀ g₁ W x v,
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff_operatorFieldApplication_eq (I := I) (M := M) g₀ g₀ W x v]
  rw [connectionDifferenceAACommCoeffField_apply (I := I) (M := M) g₀ g₁ W x v,
    swappedBackgroundCurvature_apply (I := I) (M := M) g₀ g₁ W x v,
    sharpGradKoszulResidualField_apply (I := I) (M := M) g₀ g₁ P W x v,
    ricciContractionRemainderField_apply (I := I) (M := M) g₀ g₁ P W x v,
    residualKernelTerm_apply (I := I) (M := M) g₀ g₁
      (ccTensorUnitValueSection (I := I) (M := M) g₀ W)
      (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ W)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P) x v]
  simp only [tangentSpaceModelContinuousLinearEquiv_apply]
  let donor : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
    (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from W.toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)
  let D := Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P) x
  have hdonor1 : (2 : ℝ) * (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      g₁.inner x
          (riemannOp (leviCivitaConnection (I := I) g₁) x (v 0)
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x)) (v 1) *
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 W x
          (fun j => if j = 0 then smoothOrthoFrame (I := I) g₁ x a x
            else smoothOrthoFrame (I := I) g₁ x b x)) =
      (2 : ℝ) * (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            donor
            ![(smoothOrthoFrame (I := I) g₁ x a x : E),
              (smoothOrthoFrame (I := I) g₁ x b x : E)] *
          g₁.inner x
            (riemannOp (leviCivitaConnection (I := I) g₁) x (v 0)
              (smoothOrthoFrame (I := I) g₁ x a x)
              (smoothOrthoFrame (I := I) g₁ x b x)) (v 1)) := by
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [donorWeight_apply (I := I) (M := M) g₀ W x]
    exact mul_comm _ _
  have hdonor0 : (2 : ℝ) * (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      g₀.inner x
          (riemannOp (leviCivitaConnection (I := I) g₀) x (v 0)
            (smoothOrthoFrame (I := I) g₀ x a x)
            (smoothOrthoFrame (I := I) g₀ x b x)) (v 1) *
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 W x
          (fun j => if j = 0 then smoothOrthoFrame (I := I) g₀ x a x
            else smoothOrthoFrame (I := I) g₀ x b x)) =
      (2 : ℝ) * (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            donor
            ![(smoothOrthoFrame (I := I) g₀ x a x : E),
              (smoothOrthoFrame (I := I) g₀ x b x : E)] *
          g₀.inner x
            (riemannOp (leviCivitaConnection (I := I) g₀) x (v 0)
              (smoothOrthoFrame (I := I) g₀ x a x)
              (smoothOrthoFrame (I := I) g₀ x b x)) (v 1)) := by
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [donorWeight_apply (I := I) (M := M) g₀ W x]
    exact mul_comm _ _
  rw [hdonor1, hdonor0]
  have hker2 : (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          (ccTensorUnitValueSection (I := I) (M := M) g₀ W x)
          ![(smoothOrthoFrame (I := I) g₁ x a x : E),
            (smoothOrthoFrame (I := I) g₁ x b x : E)] *
        ((1 / 2 : ℝ) *
          (D
              ![v 0, smoothOrthoFrame (I := I) g₁ x b x,
                smoothOrthoFrame (I := I) g₁ x a x, v 1]
            + D
                ![smoothOrthoFrame (I := I) g₁ x a x, v 1, v 0,
                  smoothOrthoFrame (I := I) g₁ x b x]
            - D
                ![v 0, v 1, smoothOrthoFrame (I := I) g₁ x a x,
                  smoothOrthoFrame (I := I) g₁ x b x]
            - D
                ![smoothOrthoFrame (I := I) g₁ x a x,
                  smoothOrthoFrame (I := I) g₁ x b x, v 0, v 1]))) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            donor
            ![(smoothOrthoFrame (I := I) g₁ x a x : E),
              (smoothOrthoFrame (I := I) g₁ x b x : E)] *
          ((1 / 2 : ℝ) *
            (D
                ![v 0, smoothOrthoFrame (I := I) g₁ x b x,
                  smoothOrthoFrame (I := I) g₁ x a x, v 1]
              + D
                  ![smoothOrthoFrame (I := I) g₁ x a x, v 1, v 0,
                    smoothOrthoFrame (I := I) g₁ x b x]
              - D
                  ![v 0, v 1, smoothOrthoFrame (I := I) g₁ x a x,
                    smoothOrthoFrame (I := I) g₁ x b x]
              - D
                  ![smoothOrthoFrame (I := I) g₁ x a x,
                    smoothOrthoFrame (I := I) g₁ x b x, v 0, v 1])) :=
    rfl
  rw [hker2]
  have hfold : ∀ a b : Fin (Module.finrank ℝ E),
      g₁.inner x (riemannOp (leviCivitaConnection (I := I) g₁) x (v 0)
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)) (v 1) =
        g₁.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x (v 0)
            (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)) (v 1)
        + (1 / 2 : ℝ) *
            (D
                ![v 0, smoothOrthoFrame (I := I) g₁ x a x,
                  smoothOrthoFrame (I := I) g₁ x b x, v 1]
              - D
                  ![smoothOrthoFrame (I := I) g₁ x a x, v 0,
                    smoothOrthoFrame (I := I) g₁ x b x, v 1])
        + (1 / 2 : ℝ) *
            (D
                ![v 0, smoothOrthoFrame (I := I) g₁ x b x,
                  smoothOrthoFrame (I := I) g₁ x a x, v 1]
              + D
                  ![smoothOrthoFrame (I := I) g₁ x a x, v 1, v 0,
                    smoothOrthoFrame (I := I) g₁ x b x]
              - D
                  ![v 0, v 1, smoothOrthoFrame (I := I) g₁ x a x,
                    smoothOrthoFrame (I := I) g₁ x b x]
              - D
                  ![smoothOrthoFrame (I := I) g₁ x a x,
                    smoothOrthoFrame (I := I) g₁ x b x, v 0, v 1])
        + (connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g₁ x
              (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
              (v 0) (v 1)
            + sharpGradKoszulKernelBilin (I := I) g₀ g₁ P x
                (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
                (v 0) (v 1)) := by
    intro a b
    have hv0 : tangentSpaceModelContinuousLinearEquiv (I := I) x
        (v 0 : TangentSpace I x) = v 0 := by
      rfl
    have hv1 : tangentSpaceModelContinuousLinearEquiv (I := I) x
        (v 1 : TangentSpace I x) = v 1 := by
      rfl
    have h := ricciOrderZero_core_pointwise (I := I) (M := M) g₀ g₁ P htie
      ⟨smoothExtensionTangent (I := I) x (v 0),
        smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩
      ⟨smoothOrthoFrame (I := I) g₁ x a, smoothOrthoFrame_smooth (I := I) g₁ x a⟩
      ⟨smoothOrthoFrame (I := I) g₁ x b, smoothOrthoFrame_smooth (I := I) g₁ x b⟩
      x (v 1)
    rw [hccTensor02Symm] at h
    rw [show ((⟨smoothExtensionTangent (I := I) x (v 0),
        smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      smoothExtensionTangent (I := I) x (v 0) x from rfl] at h
    rw [show ((⟨smoothOrthoFrame (I := I) g₁ x a, smoothOrthoFrame_smooth (I := I) g₁ x a⟩ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      smoothOrthoFrame (I := I) g₁ x a x from rfl] at h
    rw [show ((⟨smoothOrthoFrame (I := I) g₁ x b, smoothOrthoFrame_smooth (I := I) g₁ x b⟩ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
      smoothOrthoFrame (I := I) g₁ x b x from rfl] at h
    rw [smoothExtensionTangent_eq (I := I) x (v 0)] at h
    simp only [tangentSpaceModelContinuousLinearEquiv_apply] at h
    rw [hv0, hv1] at h
    have hq := connectionDifference_quadratic_kernel_split (I := I) (M := M) g₀ g₁ P htie hccTensor02Symm x
      (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x) (v 0) (v 1)
    exact residualCoefficient_scalar_fold _ _ _ _ _ _ _ _ _ _ _ _ h hq
  have hric : ∀ a b : Fin (Module.finrank ℝ E),
      (1 / 2 : ℝ) *
          (D
              ![v 0, smoothOrthoFrame (I := I) g₁ x a x,
                smoothOrthoFrame (I := I) g₁ x b x, v 1]
            - D
                ![smoothOrthoFrame (I := I) g₁ x a x, v 0,
                  smoothOrthoFrame (I := I) g₁ x b x, v 1]) =
        ricciContractionKernelBilin (I := I) g₀ P x
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
          (v 0) (v 1) := by
    intro a b
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let v0T : TangentSpace I x := e.symm (v 0)
    let v1T : TangentSpace I x := e.symm (v 1)
    with_unfolding_all
      change (1 / 2 : ℝ) *
          (D
                ![v 0, e (smoothOrthoFrame (I := I) g₁ x a x),
                  e (smoothOrthoFrame (I := I) g₁ x b x), v 1]
            - D
                ![e (smoothOrthoFrame (I := I) g₁ x a x), v 0,
                  e (smoothOrthoFrame (I := I) g₁ x b x), v 1]) =
        ricciContractionKernelBilin (I := I) g₀ P x
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
          v0T v1T
    have h := secondCovGrad_pair_antisym (I := I) (M := M) g₀ P
      (X := smoothExtensionTangent (I := I) x v0T)
      (Y := smoothOrthoFrame (I := I) g₁ x a)
      (smoothExtensionTangent_contMDiff (I := I) x v0T)
      (smoothOrthoFrame_smooth (I := I) g₁ x a)
      x (smoothOrthoFrame (I := I) g₁ x b x) v1T
    rw [smoothExtensionTangent_eq (I := I) x v0T] at h
    have h' :
        D
              ![v 0, e (smoothOrthoFrame (I := I) g₁ x a x),
                e (smoothOrthoFrame (I := I) g₁ x b x), v 1]
          - D
              ![e (smoothOrthoFrame (I := I) g₁ x a x), v 0,
                e (smoothOrthoFrame (I := I) g₁ x b x), v 1] =
        -(smoothCcTensorBilinForm (I := I) g₀ P x
              (riemannOp (leviCivitaConnection (I := I) g₀) x v0T
                (smoothOrthoFrame (I := I) g₁ x a x)
                (smoothOrthoFrame (I := I) g₁ x b x)) v1T
          + smoothCcTensorBilinForm (I := I) g₀ P x
              (smoothOrthoFrame (I := I) g₁ x b x)
              (riemannOp (leviCivitaConnection (I := I) g₀) x v0T
                (smoothOrthoFrame (I := I) g₁ x a x) v1T)) := by
      with_unfolding_all
        change D
              ![e v0T, e (smoothOrthoFrame (I := I) g₁ x a x),
                e (smoothOrthoFrame (I := I) g₁ x b x), e v1T]
          - D
              ![e (smoothOrthoFrame (I := I) g₁ x a x), e v0T,
                e (smoothOrthoFrame (I := I) g₁ x b x), e v1T] = _
      exact h
    rw [ricciContractionKernelBilin_apply]
    linarith only [h']
  have hcomb (a b : Fin (Module.finrank ℝ E)) :=
    congrArg
      (fun r : ℝ => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel donor
        ![(smoothOrthoFrame (I := I) g₁ x a x : E),
          (smoothOrthoFrame (I := I) g₁ x b x : E)] * r)
      (hfold a b)
  simp only [hric, mul_add] at hcomb
  have hS1 := residualCoefficient_sum_fold _ _ _ _ _ _ hcomb
  have hrow1 (a : Fin (Module.finrank ℝ E)) :=
    movingTraceRow_decomposition (I := I) (M := M) g₀ g₁ P htie hPsymm x
      donor (v 0) (v 1) a
  have hpt : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          donor
          ![(smoothOrthoFrame (I := I) g₁ x a x : E),
            (smoothOrthoFrame (I := I) g₁ x b x : E)] *
        (smoothCcTensorBilinForm (I := I) g₀ P x (smoothOrthoFrame (I := I) g₁ x b x)
            (riemannOp (leviCivitaConnection (I := I) g₀) x (v 0)
              (smoothOrthoFrame (I := I) g₁ x a x) (v 1))
          + smoothCcTensorBilinForm (I := I) g₀ P x
              (riemannOp (leviCivitaConnection (I := I) g₀) x (v 0)
                (smoothOrthoFrame (I := I) g₁ x a x)
                (smoothOrthoFrame (I := I) g₁ x b x)) (v 1)) =
      (-2 : ℝ) *
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            donor
            ![(smoothOrthoFrame (I := I) g₁ x a x : E),
              (smoothOrthoFrame (I := I) g₁ x b x : E)] *
          ricciContractionKernelBilin (I := I) g₀ P x
            (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
            (v 0) (v 1)) := by
    intro a b
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let p : TangentSpace I x := smoothOrthoFrame (I := I) g₁ x a x
    let q : TangentSpace I x := smoothOrthoFrame (I := I) g₁ x b x
    let v0T : TangentSpace I x := e.symm (v 0)
    let v1T : TangentSpace I x := e.symm (v 1)
    let Wuv : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from W.toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)
    with_unfolding_all
      change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Wuv ![e p, e q] *
          (smoothCcTensorBilinForm (I := I) g₀ P x q
              (riemannOp (leviCivitaConnection (I := I) g₀) x v0T p v1T)
            + smoothCcTensorBilinForm (I := I) g₀ P x
                (riemannOp (leviCivitaConnection (I := I) g₀) x v0T p q) v1T) =
        (-2 : ℝ) *
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Wuv ![e p, e q] *
            ricciContractionKernelBilin (I := I) g₀ P x p q v0T v1T)
      rw [ricciContractionKernelBilin_apply]
      ring
  have hrowsum1 := residualCoefficient_sum_rows _ _ _ hrow1
  have hcorr := residualCoefficient_sum_scale (-2 : ℝ) _ _ hpt
  rw [hcorr] at hrowsum1
  have hrow0 : ∀ a : Fin (Module.finrank ℝ E),
      ∑ b : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            donor
            ![(smoothOrthoFrame (I := I) g₀ x a x : E),
              (smoothOrthoFrame (I := I) g₀ x b x : E)] *
          g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x (v 0)
            (smoothOrthoFrame (I := I) g₀ x a x)
            (smoothOrthoFrame (I := I) g₀ x b x)) (v 1) =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            donor
            ![(smoothOrthoFrame (I := I) g₀ x a x : E),
              (riemannOp (leviCivitaConnection (I := I) g₀) x
                (smoothOrthoFrame (I := I) g₀ x a x) (v 0) (v 1) : E)] := by
    intro a
    have h := movingTraceRow_decomposition (I := I) (M := M) g₀ g₀ (0 : SmoothCcTensor g₀ 0 2)
      (metric_eq_self_add_zero_symm (I := I) (M := M) g₀) (smoothCcTensorBilinForm_zero_symm (I := I) (M := M) g₀) x
      donor (v 0) (v 1) a
    have hz : (∑ b : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            donor
            ![(smoothOrthoFrame (I := I) g₀ x a x : E),
              (smoothOrthoFrame (I := I) g₀ x b x : E)] *
          (smoothCcTensorBilinForm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) x
              (smoothOrthoFrame (I := I) g₀ x b x)
              (riemannOp (leviCivitaConnection (I := I) g₀) x (v 0)
                (smoothOrthoFrame (I := I) g₀ x a x) (v 1))
            + smoothCcTensorBilinForm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) x
                (riemannOp (leviCivitaConnection (I := I) g₀) x (v 0)
                  (smoothOrthoFrame (I := I) g₀ x a x)
                  (smoothOrthoFrame (I := I) g₀ x b x)) (v 1))) = 0 :=
      Finset.sum_eq_zero (fun b _ => by
        let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
        let p : TangentSpace I x := smoothOrthoFrame (I := I) g₀ x a x
        let q : TangentSpace I x := smoothOrthoFrame (I := I) g₀ x b x
        let v0T : TangentSpace I x := e.symm (v 0)
        let v1T : TangentSpace I x := e.symm (v 1)
        let Wuv : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
          (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from W.toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)
        with_unfolding_all
          change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel Wuv ![e p, e q] *
              (smoothCcTensorBilinForm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) x q
                  (riemannOp (leviCivitaConnection (I := I) g₀) x v0T p v1T)
                + smoothCcTensorBilinForm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) x
                    (riemannOp (leviCivitaConnection (I := I) g₀) x v0T p q) v1T) = 0
          rw [ccTensorBilin_zero, ccTensorBilin_zero, add_zero, mul_zero])
    rw [h, hz, add_zero]
  have hrowsum0 := Finset.sum_congr rfl
    (fun a (_ : a ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E)))) => hrow0 a)
  rw [hS1, hrowsum1, hrowsum0]
  exact residualCoefficient_scalar_balance _ _ _ _ _ _




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient

end
