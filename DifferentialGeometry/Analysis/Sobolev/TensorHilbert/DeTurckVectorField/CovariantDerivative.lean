module

public import Mathlib.Analysis.MeanInequalities
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField.L2JetBound

@[expose] public section

noncomputable section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField

open DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath (metricPerturbationPath)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private def tangentModel {n : ℕ} (x : M) (v : Fin n → TangentSpace I x) : Fin n → E :=
  fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)

def deTurckVectorFieldSection (g₁ g_bg : SmoothRiemannianMetric I M) :
    Π b : M, TangentSpace I b :=
  fun b => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g_bg :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b

def metricLoweredConnectionDifference (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 3 :=
  Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ - Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg

def deTurckVectorFieldCovector (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 1 :=
  OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 1 (cometricCastG0 (I := I) g₀ g₁)
    (metricLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)

def deTurckVectorFieldCovariantDerivativeLoweredBase (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 1 (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg))

def connectionDifferenceRaisedEndomorphism (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 1 2 :=
  DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
      (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))

def deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 1 2 (connectionDifferenceRaisedEndomorphism (I := I) (M := M) g₀ g₁)
    (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg)

def deTurckVectorFieldCovariantDerivativeLowered (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₁ g_bg + deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem deTurckVectorFieldCovector_base_sub (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g₀ - deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 1 (cometricCastG0 (I := I) g₀ g₁)
        (metricLoweredConnectionDifference (I := I) (M := M) g₀ g_bg g₀) := by
  unfold deTurckVectorFieldCovector
  rw [← OperatorField.Basic.Spectral.operatorFieldApplication_sub_right]
  congr 1
  unfold metricLoweredConnectionDifference
  abel

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma connectionDifferenceLoweredCc_unitModel' (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    unitModel (I := I) (M := M) g₀ 3 (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x =
      Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Connection.metricLoweredConnectionDifferenceCovector (I := I) g₀ g₁ x) := by
  rw [unitModel]
  rw [show (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁).toSection x (unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (DifferentialGeometry.Geometry.Connection.metricLoweredConnectionDifferenceField (I := I) g₀ g₁ x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma metricLoweredConnectionDifference_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 3
        (metricLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
      g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x (m 0) (m 1)) (m 2) := by
  rw [metricLoweredConnectionDifference, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_sub, sub_apply,
    connectionDifferenceLoweredCc_unitModel_apply, connectionDifferenceLoweredCc_unitModel_apply]
  rw [show g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) (m 1)) (m 2) -
        g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x (m 0) (m 1)) (m 2) =
      g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) (m 1) -
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x (m 0) (m 1)) (m 2) from by
    rw [map_sub, sub_apply]]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifference_cocycle (I := I) g₀ g₁ g_bg x (m 0) (m 1)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricLoweredConnectionDifference_sub
    (g gT gU g_bg : SmoothRiemannianMetric I M) :
    metricLoweredConnectionDifference (I := I) (M := M) g gT g_bg -
        metricLoweredConnectionDifference (I := I) (M := M) g gU g_bg =
      Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
        Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU := by
  simp only [metricLoweredConnectionDifference]
  abel

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem metricLoweredConnectionDifference_self
    (g : SmoothRiemannianMetric I M) :
    metricLoweredConnectionDifference (I := I) (M := M) g g g = 0 := by
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  apply ContinuousMultilinearMap.ext
  intro m
  have hm : m = fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)) := by
    funext i
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hm, metricLoweredConnectionDifference_unitModel_apply]
  simp only [DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_self, Pi.zero_apply,
    zero_apply, map_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma wOmega_toSection_unit (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg).toSection x)
      (unitTensor (I := I) (M := M) x) =
      cometricDoubleTraceFib (I := I) g₁ 1 x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (metricLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x)
          (unitTensor (I := I) (M := M) x)) := by
  rw [deTurckVectorFieldCovector, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  rfl

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma deTurckVectorFieldCovector_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (z : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 1 (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg) x
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z) =
      g₀.inner x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) z := by
  classical
  rw [unitModel, wOmega_toSection_unit]
  set D : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (metricLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x)
      (unitTensor (I := I) (M := M) x) with hD
  have hdiag := DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_eq_orthoFrame_diag (I := I) g₁ 1 x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x) D
  rw [hdiag]
  rw [show Tensor0SSpace.toModel
        (∑ i : Fin (Module.finrank ℝ E),
          tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D
              (smoothOrthoFrame (I := I) g₁ x i x))
            (smoothOrthoFrame (I := I) g₁ x i x)) =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D
              (smoothOrthoFrame (I := I) g₁ x i x))
            (smoothOrthoFrame (I := I) g₁ x i x)) from
    map_sum (tensor0SSpaceContinuousLinearEquiv (𝕜 := ℝ) (I := I) 1 x) _ _]
  rw [sum_apply]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D
              (smoothOrthoFrame (I := I) g₁ x i x))
            (smoothOrthoFrame (I := I) g₁ x i x))
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z) =
        g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
          (smoothOrthoFrame (I := I) g₁ x i x)
          (smoothOrthoFrame (I := I) g₁ x i x)) z := by
    intro i
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D
        (smoothOrthoFrame (I := I) g₁ x i x))
      (v0 := smoothOrthoFrame (I := I) g₁ x i x)
      (vs := fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z)]
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := D) (v0 := smoothOrthoFrame (I := I) g₁ x i x)
      (vs := Fin.cons
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x i x))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z))]
    have hm : Tensor0SSpace.toModel D
        (tangentModel x
          ![smoothOrthoFrame (I := I) g₁ x i x,
            smoothOrthoFrame (I := I) g₁ x i x, z]) =
        unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) x
          (tangentModel x
            ![smoothOrthoFrame (I := I) g₁ x i x,
              smoothOrthoFrame (I := I) g₁ x i x, z]) := by
      rw [unitModel, ← hD]
    rw [show Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x i x))
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x i x))
            (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z)) =
        tangentModel x
          ![smoothOrthoFrame (I := I) g₁ x i x,
            smoothOrthoFrame (I := I) g₁ x i x, z] from by
      funext k
      fin_cases k <;> rfl]
    unfold tangentModel at hm
    unfold tangentModel
    rw [hm, metricLoweredConnectionDifference_unitModel_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [show (∑ i : Fin (Module.finrank ℝ E),
        g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
          (smoothOrthoFrame (I := I) g₁ x i x)
          (smoothOrthoFrame (I := I) g₁ x i x)) z) =
      g₀.inner x (∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
          (smoothOrthoFrame (I := I) g₁ x i x)
          (smoothOrthoFrame (I := I) g₁ x i x)) z from by
    rw [map_sum, sum_apply]]
  rw [deTurckVectorFieldSection, ← DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.deTurckVF_eq_orthoFrame_trace (I := I) g₁ g_bg x]

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma wOmega_toSection_unit_eq_flat (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg).toSection x)
      (unitTensor (I := I) (M := M) x) =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  have hm : m = fun _ : Fin 1 => m 0 := by
    funext k; fin_cases k; rfl
  rw [hm]
  have hL : Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg).toSection x)
        (unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => m 0) =
      g₀.inner x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
    change unitModel (I := I) (M := M) g₀ 1
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg) x
        (fun _ : Fin 1 => m 0) = _
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      deTurckVectorFieldCovector_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
  rw [hL]
  have hR : Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x))
      (fun _ : Fin 1 => m 0) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
    congr 1
  rw [hR, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private lemma tensor0SCovariantDerivative01_consEval_leibnizDefect
    (g₀ : SmoothRiemannianMetric I M) (V : Π b : M, Tensor0SSpace 1 I b) {x : M}
    (hV : TensorSectionMDiffAt (I := I) 1 V x)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show CovariantDerivative I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E) (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x) from by
          let : (leviCivitaConnection (I := I) g₀).ContMDiffCovariantDerivative ∞ := by
            exact (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)
          exact TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀)) V x v)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          (fun i => Fin.elim0 i)) =
      NormedSpace.fromTangentSpace
          (Tensor0SSpace.toModel (V x)
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
              (fun i => Fin.elim0 i)))
          (mfderiv I 𝓘(ℝ)
            (fun b : M =>
              Tensor0SSpace.toModel (V b)
                (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Y b))
                  (fun i => Fin.elim0 i))) x v)
        - Tensor0SSpace.toModel (V x)
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x v))
              (fun i => Fin.elim0 i)) := by
  classical
  have hpeel := tensor0SCovariantDerivative_succ_consEval_peel
    (I := I) (M := M) g₀ 0 V hV Y v (fun i => Fin.elim0 i)
  have hbase : Tensor0SSpace.toModel
      ((show CovariantDerivative I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E) (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x) from by
        let : (leviCivitaConnection (I := I) g₀).ContMDiffCovariantDerivative ∞ := by
          exact (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)
        exact TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g₀))
        (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M V y (Y y)) x v)
      (fun i => Fin.elim0 i) =
      NormedSpace.fromTangentSpace
        (Tensor0SSpace.toModel (V x)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
            (fun i => Fin.elim0 i)))
        (mfderiv I 𝓘(ℝ)
          (fun b : M =>
            Tensor0SSpace.toModel (V b)
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Y b))
                (fun i => Fin.elim0 i))) x v) := by
    have hzero := tensor0SCovariantDerivative_zero_toModel_apply (I := I) (M := M) g₀
      (fun b : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M V b (Y b)) x v
    rw [hzero]
    have hfun : DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
        (fun b : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M V b (Y b)) =
        (fun b : M =>
          Tensor0SSpace.toModel (V b)
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Y b))
              (fun i => Fin.elim0 i))) := by
      funext b
      rw [scalarFn_eq_toModel_elim0 (I := I) (M := M)]
      rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 0) (T := V)]
      rw [Multilinear.Bundle.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
        (T := V b) (v0 := Y b) (vs := (fun i => Fin.elim0 i))]
    exact congrArg (fun g => NormedSpace.fromTangentSpace (g x)
      ((mfderiv I 𝓘(ℝ, ℝ) g x) v)) hfun
  rw [hpeel, hbase]

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma wOmega_toSection_unitZero (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (b : M) :
    (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 1 I b from
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg).toSection b)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) b) =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg b) :=
  wOmega_toSection_unit_eq_flat (I := I) (M := M) g₀ g₁ g_bg b

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma unitEvalSection_wOmega_toModel (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (b : M) (z : TangentSpace I b) :
    Tensor0SSpace.toModel (unitEvalSection (I := I) (M := M) g₀ 1
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg) b)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b z)
        (fun i => Fin.elim0 i)) =
      g₀.inner b (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg b) z := by
  rw [unitEvalSection_apply, wOmega_toSection_unitZero]
  have h : Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg b))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b z)
        (fun i => Fin.elim0 i)) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg b)) z := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
    change Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg b))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b z)
          (fun i => Fin.elim0 i)) =
      Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg b))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) b z)
    congr 1
    funext k
    refine Fin.cases rfl (fun j => j.elim0) k
  rw [h, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma wVF_contMDiff (g₁ g_bg : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg b)) :=
  (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g_bg).contMDiff

omit [SigmaCompactSpace M] [I.Boundaryless] in
lemma deTurckVectorFieldCovariantDerivativeLoweredBase_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (u w : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 2
        (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g₀ g₁ g_bg) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x ((![u, w] : Fin 2 → TangentSpace I x) i)) =
      g₀.inner x
        ((leviCivitaConnection (I := I) g₀).toFun (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) x w) u := by
  classical
  obtain ⟨Y, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x u
  rw [deTurckVectorFieldCovariantDerivativeLoweredBase, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((![u, w] : Fin 2 → TangentSpace I x) ((Equiv.swap (0 : Fin 2) 1) i))) =
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((![w, u] : Fin 2 → TangentSpace I x) i)) from by
    funext i
    fin_cases i <;> rfl]
  rw [unitModel]
  rw [CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g₀ 0 1
    (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg) x (unitTensor (I := I) (M := M) x)
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((![w, u] : Fin 2 → TangentSpace I x) i))]
  change Tensor0SSpace.toModel
      ((CovariantGradient.tensorCovDerivAt (I := I) (M := M) g₀ 0 1
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg) x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x w))
        (unitTensor (I := I) (M := M) x))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((![u] : Fin 1 → TangentSpace I x) i)) = _
  rw [CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g₀ 0 1
    (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg) x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x w),
    ContinuousLinearEquiv.symm_apply_apply]
  rw [show unitTensor (I := I) (M := M) x = DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x from rfl]
  rw [covDeriv_unit_eval_eq (I := I) (M := M) g₀ 1
    (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg).toSection x w]
  have hV : TensorSectionMDiffAt (I := I) 1
      (unitEvalSection (I := I) (M := M) g₀ 1 (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg)) x :=
    ((contMDiff_unitEvalSection (I := I) (M := M) g₀ 1
      (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg)) x).mdifferentiableAt (by simp)
  have hgen : (fun y : M =>
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 1 I y from
        (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
      unitEvalSection (I := I) (M := M) g₀ 1 (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg) := rfl
  rw [hgen]
  rw [show (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((![u] : Fin 1 → TangentSpace I x) i)) =
      Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
        (fun i => Fin.elim0 i) from by
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [hYx]; rfl]
  rw [tensor0SCovariantDerivative01_consEval_leibnizDefect (I := I) (M := M) g₀
    (unitEvalSection (I := I) (M := M) g₀ 1 (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg)) hV Y w]
  have hscal : (fun b : M =>
      Tensor0SSpace.toModel
        (unitEvalSection (I := I) (M := M) g₀ 1 (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg) b)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Y b))
          (fun i => Fin.elim0 i))) =
      (fun b : M => g₀.inner b (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg b) (Y b)) := by
    funext b
    exact unitEvalSection_wOmega_toModel (I := I) (M := M) g₀ g₁ g_bg b (Y b)
  rw [hscal]
  change ((mfderiv I 𝓘(ℝ)
      (fun b : M => g₀.inner b (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg b) (Y b)) x) w : ℝ) - _ = _
  have hlei := leibniz_inner (I := I) (M := M) g₀
    (V := deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) (W := fun b => Y b)
    (wVF_contMDiff (I := I) (M := M) g₁ g_bg) Y.contMDiff (x := x) w
  rw [hlei]
  rw [show Tensor0SSpace.toModel
      (unitEvalSection (I := I) (M := M) g₀ 1 (deTurckVectorFieldCovector (I := I) (M := M) g₀ g₁ g_bg) x)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x w))
        (fun i => Fin.elim0 i)) =
      g₀.inner x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x)
        ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x w) from
    unitEvalSection_wOmega_toModel (I := I) (M := M) g₀ g₁ g_bg x _]
  rw [hYx]
  abel

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (u w : TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 2
        (deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![u, w] : Fin 2 → TangentSpace I x) i)) =
      g₀.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) w) u := by
  classical
  rw [unitModel, deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  rw [ContinuousLinearMap.comp_apply]
  rw [wOmega_toSection_unit_eq_flat (I := I) (M := M) g₀ g₁ g_bg x]
  rw [connectionDifferenceRaisedEndomorphism, DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field_toSection]
  set D : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)
      (unitTensor (I := I) (M := M) x) with hD
  rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 1 x D
    (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x))]
  rw [DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM (I := I) g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x)]
  rw [interior_product_toModel_eval (I := I) (M := M) (1 + 1) x
    (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) D ![u, w]]
  have hDm : Tensor0SSpace.toModel D
      (tangentModel x
        ![deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x, u, w]) =
      unitModel (I := I) (M := M) g₀ 3
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)) x
        (tangentModel x
          ![deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x, u, w]) := by
    rw [unitModel, ← hD]
  rw [show Fin.cons
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![u, w] : Fin 2 → TangentSpace I x) i)) =
      tangentModel x
        ![deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x, u, w] from by
    funext k
    fin_cases k <;> rfl]
  rw [hDm, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i => tangentModel x
        (![deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x, u, w] :
          Fin 3 → TangentSpace I x) ((Equiv.swap (1 : Fin 3) 2) i)) =
      tangentModel x
        ![deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x, w, u] from by
    funext i
    fin_cases i <;> rfl]
  unfold tangentModel
  rw [connectionDifferenceLoweredCc_unitModel_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma wEndo_eq_covDeriv_add_connectionDifference (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (w : TangentSpace I x) :
    Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x w =
      (leviCivitaConnection (I := I) g₀).toFun (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) x w +
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) w := by
  have hW : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg b)) x :=
    ((wVF_contMDiff (I := I) (M := M) g₁ g_bg) x).mdifferentiableAt (by simp)
  have hcd := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) g₁ g₀
    (σ := deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) (x := x) hW w
  have hEndo : Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x w =
      (leviCivitaConnection (I := I) g₁).toFun (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) x w := rfl
  rw [hEndo, hcd]
  abel

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma cotangentToDual_cometricRaiseSlot0
    (g₀ : SmoothRiemannianMetric I M) (A : SmoothCcTensor g₀ 0 2) (x : M)
    (om : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 A).toSection x) om) w =
      unitModel (I := I) (M := M) g₀ 2 A x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![inverseMetricSharpFib (I := I) g₀ x om, w] :
            Fin 2 → TangentSpace I x) i)) := by
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field_toSection]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 0 x _ om]
  rw [show (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              A.toSection x)
            (unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w) : ℝ) =
      Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              A.toSection x)
            (unitTensor (I := I) (M := M) x)))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w) from by
    rw [Tensor0SSpace.toModel_apply_model_vector]
    congr 1]
  rw [interior_product_toModel_eval (I := I) (M := M) (0 + 1) x
    (inverseMetricSharpFib (I := I) g₀ x om)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
        A.toSection x)
      (unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w)]
  rw [unitModel]
  congr 1
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun j' => j'.elim0) j
    rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma cotangentToDual_cometricRaise_wAlpha
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) (om : Tensor0SSpace 1 I x)
    (w : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (deTurckVectorFieldCovariantDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg)).toSection x) om) w =
      unitModel (I := I) (M := M) g₀ 2 (deTurckVectorFieldCovariantDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![inverseMetricSharpFib (I := I) g₀ x om, w] :
            Fin 2 → TangentSpace I x) i)) :=
  cotangentToDual_cometricRaiseSlot0 (I := I) (M := M) g₀
    (deTurckVectorFieldCovariantDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg) x om w

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg =
      DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
        (deTurckVectorFieldCovariantDerivativeLowered (I := I) (M := M) g₀ g₁ g_bg) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
  rw [cotangentToDual_cometricRaise_wAlpha (I := I) (M := M) g₀ g₁ g_bg x om w]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg).toSection x) om =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) om from rfl]
  rw [Tensor.CovGrad.OperatorField.Calculus.cotangent_slot_apply (I := I) (M := M) x
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) om w]
  rw [wEndo_eq_covDeriv_add_connectionDifference (I := I) (M := M) g₀ g₁ g_bg x w]
  rw [deTurckVectorFieldCovariantDerivativeLowered, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add, add_apply,
    deTurckVectorFieldCovariantDerivativeLoweredBase_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (inverseMetricSharpFib (I := I) g₀ x om) w,
    deTurckVectorFieldCovariantDerivativeLoweredConnectionDifference_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (inverseMetricSharpFib (I := I) g₀ x om) w]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om
        ((leviCivitaConnection (I := I) g₀).toFun (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) x w +
          DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) w) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om
          ((leviCivitaConnection (I := I) g₀).toFun (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) x w) +
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) w) from by
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, map_add]]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om
        ((leviCivitaConnection (I := I) g₀).toFun (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) x w) =
      g₀.inner x (inverseMetricSharpFib (I := I) g₀ x om)
        ((leviCivitaConnection (I := I) g₀).toFun (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) x w) from by
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
    exact (inverseMetricSharpFib_inner (I := I) g₀ x om
      ((leviCivitaConnection (I := I) g₀).toFun (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) x w)).symm]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) w) =
      g₀.inner x (inverseMetricSharpFib (I := I) g₀ x om)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) w) from by
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
    exact (inverseMetricSharpFib_inner (I := I) g₀ x om
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) w)).symm]
  rw [g₀.symm x (inverseMetricSharpFib (I := I) g₀ x om)
    ((leviCivitaConnection (I := I) g₀).toFun (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg) x w),
    g₀.symm x (inverseMetricSharpFib (I := I) g₀ x om)
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (deTurckVectorFieldSection (I := I) (M := M) g₁ g_bg x) w)]
end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField

end
