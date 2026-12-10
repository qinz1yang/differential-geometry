module

public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField.L2JetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.OrderZero.Identities
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]



omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem covariantJetJointSmoothness_sub_local (g₀ : SmoothRiemannianMetric I M) {r : ℕ}
    (A B : ℝ → SmoothCcTensor g₀ r 2) {δ δ' : ℝ}
    (hA : CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r A (δ := δ) (δ' := δ'))
    (hB : CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r B (δ := δ) (δ' := δ')) :
    CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r
      (fun s => A s - B s) (δ := δ) (δ' := δ') := by
  have hsub := jointTotalSpaceRS_sub_local (I := I) (M := M) (r := r) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => (A p.2).toSection p.1)
    (fun p : M × ℝ => (B p.2).toSection p.1)
    hA hB
  refine hsub.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel r 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r 2 I z) p.1 t) ?_
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]

omit [SigmaCompactSpace M] in
theorem covariantDerivativeTermField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (g_bg : SmoothRiemannianMetric I M) :
    CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g_bg) (δ := δ) (δ' := δ) := by
  have h := Tensor.CovGrad.RicciDeTurck.deTurckLieConnectionDifferenceDerivativeBiContrFib_metricPerturbationPath_jointContMDiffOn (I := I) (M := M)
    g₀ T 0 hδ hδZ g_bg
  refine h.congr (fun p _ => ?_)
  rfl

omit [SigmaCompactSpace M] in
theorem endomorphismTermField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (g_bg : SmoothRiemannianMetric I M) :
    CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g_bg) (δ := δ) (δ' := δ) := by
  have hC := Tensor.CovGrad.RicciDeTurck.deTurckLieCoeffField_metricPerturbationPath_jointContMDiff (I := I)
    g₀ T 0 hδ hδZ g_bg
  have hA := covariantDerivativeTermField_metricPerturbationPath_covariantJetJointSmoothness (I := I) (M := M)
    g₀ T hδ hδZ g_bg
  have hsub := jointTotalSpaceRS_sub_local (I := I) (M := M) (r := 2) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
    (fun p : M × ℝ => (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).toSection p.1)
    (fun p : M × ℝ => (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).toSection p.1)
    hC hA
  refine hsub.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I z) p.1 t) ?_
  change (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).toSection p.1 =
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).toSection p.1
      - (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).toSection p.1
  have hsplit : deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg
        - deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact (deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) g_bg).symm
  rw [hsplit, SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]

private def palatiniVFSec (g₁ gA gB : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gA : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) -
    (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gB : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma palatiniVFSec_apply (g₁ gA gB : SmoothRiemannianMetric I M) (b : M) :
    palatiniVFSec (I := I) (M := M) g₁ gA gB b =
      (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gA :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b -
        (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gB :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b := by
  rw [palatiniVFSec, ContMDiffSection.coe_sub, Pi.sub_apply]

def palatiniXiFix (g₀ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 3 :=
  Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₀ - Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg

private def palatiniOmegaAtConnectionMetric (g₀ g₁ gc : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 1 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 (cometricDoubleTraceCast (I := I) g₀ g₁)
    (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ - Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gc)

def palatiniOmega (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 1 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 (cometricDoubleTraceCast (I := I) g₀ g₁)
    (palatiniXiFix (I := I) (M := M) g₀ g_bg)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniOmega_eq_sub (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    palatiniOmega (I := I) (M := M) g₀ g₁ g_bg =
      palatiniOmegaAtConnectionMetric (I := I) (M := M) g₀ g₁ g_bg - palatiniOmegaAtConnectionMetric (I := I) (M := M) g₀ g₁ g₀ := by
  rw [palatiniOmegaAtConnectionMetric, palatiniOmegaAtConnectionMetric, ← OperatorField.ccOperatorFieldComp_sub_right, palatiniOmega]
  congr 1
  rw [palatiniXiFix]
  abel

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma palatiniConnectionDifferenceLoweredCc_unitModel_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x m =
      g₀.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [Tensor.CovGrad.ConnectionDifference.unitModel_metricLoweredConnectionDifferenceCoefficient]
  rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma unitModel_metricLoweredConnectionDifferenceCoefficient_sub_apply (g₀ g₁ gc : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ - Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gc) x m =
      g₀.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gc x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [Tensor.CovGrad.unitModel_sub, sub_apply,
    palatiniConnectionDifferenceLoweredCc_unitModel_apply, palatiniConnectionDifferenceLoweredCc_unitModel_apply]
  rw [show g₀.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) -
      g₀.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gc g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) =
      g₀.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)) -
          DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gc g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) from by
    rw [map_sub, sub_apply]]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifference_cocycle (I := I) g₀ g₁ gc x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniOmegaAtConnectionMetric_toSection_unit (g₀ g₁ gc : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
        (palatiniOmegaAtConnectionMetric (I := I) (M := M) g₀ g₁ gc).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      cometricDoubleTraceFib (I := I) g₁ 1 x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ - Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gc).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) := by
  rw [palatiniOmegaAtConnectionMetric, OperatorField.operatorFieldComposition_toSection]
  rfl

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniOmegaAtConnectionMetric_unitModel_apply (g₀ g₁ gc : SmoothRiemannianMetric I M) (x : M)
    (z : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 1 (palatiniOmegaAtConnectionMetric (I := I) (M := M) g₀ g₁ gc) x
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z) =
      g₀.inner x ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gc :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) z := by
  classical
  rw [Tensor.CovGrad.UnitModel.unitModel, palatiniOmegaAtConnectionMetric_toSection_unit]
  set D : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ - Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gc).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) with hD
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
        g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gc x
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
        (Fin.cons
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₁ x i x))
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x i x))
            (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z))) =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ - Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gc) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x i x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x i x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x z] := by
      rw [Tensor.CovGrad.UnitModel.unitModel, ← hD]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hm, unitModel_metricLoweredConnectionDifferenceCoefficient_sub_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, ContinuousLinearEquiv.symm_apply_apply]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [show (∑ i : Fin (Module.finrank ℝ E),
        g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gc x
          (smoothOrthoFrame (I := I) g₁ x i x)
          (smoothOrthoFrame (I := I) g₁ x i x)) z) =
      g₀.inner x (∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gc x
          (smoothOrthoFrame (I := I) g₁ x i x)
          (smoothOrthoFrame (I := I) g₁ x i x)) z from by
    rw [map_sum, sum_apply]]
  rw [← DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.deTurckVF_eq_orthoFrame_trace (I := I) g₁ gc x]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniOmega_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (z : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x z) =
      g₀.inner x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) z := by
  rw [palatiniOmega_eq_sub, Tensor.CovGrad.unitModel_sub, sub_apply,
    palatiniOmegaAtConnectionMetric_unitModel_apply, palatiniOmegaAtConnectionMetric_unitModel_apply, palatiniVFSec_apply]
  rw [map_sub, sub_apply]

def palatiniAlphaA (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1)
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg))

def palatiniAlphaB (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 1 2 (DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0 (I := I) (M := M) g₀ g₁)
    (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)

def palatiniAlpha (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 2 :=
  palatiniAlphaA (I := I) (M := M) g₀ g₁ g_bg + palatiniAlphaB (I := I) (M := M) g₀ g₁ g_bg

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private lemma palatiniTensor0SCovDeriv01_consEval_leibnizDefect
    (g₀ : SmoothRiemannianMetric I M) (V : Π b : M, Tensor0SSpace 1 I b) {x : M}
    (hV : TensorSectionMDiffAt (I := I) 1 V x)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 1 (leviCivitaConnection (I := I) g₀) V x v)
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
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g₀)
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
    rw [tensor0SCovariantDerivative_zero_toModel_apply (I := I) (M := M) g₀
      (fun b : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M V b (Y b)) x v]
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

open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM) in
open DifferentialGeometry.Geometry.Metric (cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM) in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniOmega_toSection_unit_eq_flat (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
        (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      g0FlatCLM (I := I) g₀ x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  have hm : m = fun _ : Fin 1 => m 0 := by
    funext k; fin_cases k; rfl
  rw [hm]
  have hL : Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 1 I x from
        (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg).toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => m 0) =
      g₀.inner x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
    change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 1
        (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x (fun _ : Fin 1 => m 0) = _
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      palatiniOmega_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
  rw [hL]
  have hR : Tensor0SSpace.toModel
      (g0FlatCLM (I := I) g₀ x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x))
      (fun _ : Fin 1 => m 0) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        (g0FlatCLM (I := I) g₀ x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
    rw [Tensor0SSpace.toModel_apply_model_vector, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
  rw [hR, cotangentToDual_g0FlatCLM]

open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM) in
open DifferentialGeometry.Geometry.Metric (cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM) in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniUnitEvalSection_bdOmega_toModel (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (b : M) (z : TangentSpace I b) :
    Tensor0SSpace.toModel (unitEvalSection (I := I) (M := M) g₀ 1
        (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) b)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b z)
        (fun i => Fin.elim0 i)) =
      g₀.inner b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) z := by
  rw [unitEvalSection_apply]
  rw [show (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) b) = Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) b from rfl]
  rw [palatiniOmega_toSection_unit_eq_flat]
  have h : Tensor0SSpace.toModel
      (g0FlatCLM (I := I) g₀ b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b z)
        (fun i => Fin.elim0 i)) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        (g0FlatCLM (I := I) g₀ b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b)) z := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
    change Tensor0SSpace.toModel
        (g0FlatCLM (I := I) g₀ b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b z)
          (fun i => Fin.elim0 i)) =
      Tensor0SSpace.toModel
        (g0FlatCLM (I := I) g₀ b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) b z)
    congr 1
    funext k
    refine Fin.cases rfl (fun j => j.elim0) k
  rw [h, cotangentToDual_g0FlatCLM]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma palatiniAlphaA_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (u w : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (palatiniAlphaA (I := I) (M := M) g₀ g₁ g_bg) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] =
      g₀.inner x
        ((leviCivitaConnection (I := I) g₀).toFun
          (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w) u := by
  classical
  obtain ⟨Y, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x u
  rw [palatiniAlphaA, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w] : Fin 2 → E)
      ((Equiv.swap (0 : Fin 2) 1) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x w,
        tangentSpaceModelContinuousLinearEquiv (I := I) x u] from by
    funext i; fin_cases i <;> simp]
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g₀ 0 1
    (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)
    ![tangentSpaceModelContinuousLinearEquiv (I := I) x w,
      tangentSpaceModelContinuousLinearEquiv (I := I) x u]]
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x w,
      tangentSpaceModelContinuousLinearEquiv (I := I) x u] : Fin 2 → E) 0 =
      tangentSpaceModelContinuousLinearEquiv (I := I) x w from rfl]
  rw [show Matrix.vecTail
      (![tangentSpaceModelContinuousLinearEquiv (I := I) x w,
        tangentSpaceModelContinuousLinearEquiv (I := I) x u] : Fin 2 → E) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x u] from by
    funext k
    refine Fin.cases rfl (fun j => j.elim0) k]
  rw [CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g₀ 0 1
    (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x w)]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [show Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x = DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x from rfl]
  rw [covDeriv_unit_eval_eq (I := I) (M := M) g₀ 1
    (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg).toSection x w]
  have hV : TensorSectionMDiffAt (I := I) 1
      (unitEvalSection (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)) x :=
    ((contMDiff_unitEvalSection (I := I) (M := M) g₀ 1
      (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)) x).mdifferentiableAt (by simp)
  have hgen : (fun y : M =>
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 1 I y from
        (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
      unitEvalSection (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) := rfl
  rw [hgen]
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x u] : Fin 1 → E) =
      Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
        (fun i => Fin.elim0 i) from by
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [hYx]; rfl]
  rw [palatiniTensor0SCovDeriv01_consEval_leibnizDefect (I := I) (M := M) g₀
    (unitEvalSection (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg)) hV Y w]
  have hscal : (fun b : M =>
      Tensor0SSpace.toModel
        (unitEvalSection (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) b)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Y b))
          (fun i => Fin.elim0 i))) =
      (fun b : M => g₀.inner b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) (Y b)) := by
    funext b
    exact palatiniUnitEvalSection_bdOmega_toModel (I := I) (M := M) g₀ g₁ g_bg b (Y b)
  rw [hscal]
  have hlei := leibniz_inner (I := I) (M := M) g₀
    (V := fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) (W := fun b => Y b)
    (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀).contMDiff Y.contMDiff (x := x) w
  change ((mfderiv I 𝓘(ℝ)
      (fun b : M => g₀.inner b (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) (Y b)) x) w : ℝ) - _ = _
  rw [hlei]
  rw [show Tensor0SSpace.toModel
      (unitEvalSection (I := I) (M := M) g₀ 1 (palatiniOmega (I := I) (M := M) g₀ g₁ g_bg) x)
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x w))
        (fun i => Fin.elim0 i)) =
      g₀.inner x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x)
        ((leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x w) from
    palatiniUnitEvalSection_bdOmega_toModel (I := I) (M := M) g₀ g₁ g_bg x _]
  rw [hYx]
  abel

open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM) in
open DifferentialGeometry.Geometry.Metric (cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM) in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniAlphaB_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (u w : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (palatiniAlphaB (I := I) (M := M) g₀ g₁ g_bg) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] =
      g₀.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w) u := by
  classical
  rw [Tensor.CovGrad.UnitModel.unitModel, palatiniAlphaB, OperatorField.operatorFieldComposition_toSection]
  rw [ContinuousLinearMap.comp_apply]
  rw [palatiniOmega_toSection_unit_eq_flat (I := I) (M := M) g₀ g₁ g_bg x]
  rw [DeTurckRicci.VectorField.connectionDifferenceRaisedSwapSlot0, DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field_toSection]
  set D : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) with hD
  rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 1 x D
    (g0FlatCLM (I := I) g₀ x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x))]
  rw [inverseMetricSharpFib_g0FlatCLM (I := I) g₀ x (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x)]
  have hinterior := DeTurckRicci.VectorField.interior_product_toModel_eval (I := I) (M := M) (1 + 1) x
    (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) D ![u, w]
  change Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (1 + 1) x
        (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) D)
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
        tangentSpaceModelContinuousLinearEquiv (I := I) x w] = _ at hinterior
  rw [hinterior]
  have hDm : Tensor0SSpace.toModel D
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x))
        (fun k : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![u, w] : Fin 2 → TangentSpace I x) k))) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x),
          tangentSpaceModelContinuousLinearEquiv (I := I) x u,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
    rw [Tensor.CovGrad.UnitModel.unitModel, ← hD]
    rfl
  rw [hDm, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x
        (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x),
      tangentSpaceModelContinuousLinearEquiv (I := I) x u,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w] : Fin 3 → E)
        ((Equiv.swap (1 : Fin 3) 2) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x
          (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x w,
        tangentSpaceModelContinuousLinearEquiv (I := I) x u] from by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]]
  rw [palatiniConnectionDifferenceLoweredCc_unitModel_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, ContinuousLinearEquiv.symm_apply_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniLeviCivita_toFun_sub (g₀ : SmoothRiemannianMetric I M)
    (A B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (w : TangentSpace I x) :
    (leviCivitaConnection (I := I) g₀).toFun (fun b => A b - B b) x w =
      (leviCivitaConnection (I := I) g₀).toFun (fun b => A b) x w -
        (leviCivitaConnection (I := I) g₀).toFun (fun b => B b) x w := by
  have hsub : (fun b : M => A b - B b) =
      (fun b : M => A b) + (fun b : M => ((-1 : ℝ) • B) b) := by
    funext b
    rw [Pi.add_apply, ContMDiffSection.coe_smul, Pi.smul_apply, neg_one_smul,
      sub_eq_add_neg]
  have hadd := (leviCivitaConnection (I := I) g₀).isCovariantDerivativeOnUniv.add
    (σ := fun b : M => A b) (σ' := fun b : M => ((-1 : ℝ) • B) b) (x := x)
    (A.mdifferentiableAt (x := x)) (((-1 : ℝ) • B).mdifferentiableAt (x := x))
  have hsmul := (leviCivitaConnection (I := I) g₀).isCovariantDerivativeOnUniv.smul_const
    (σ := fun b : M => B b) (a := (-1 : ℝ)) (x := x) (B.mdifferentiableAt (x := x))
  have hcoe : (fun b : M => ((-1 : ℝ) • B) b) = (-1 : ℝ) • (fun b : M => B b) := by
    funext b
    rw [ContMDiffSection.coe_smul]
  rw [hsub, hadd]
  rw [hcoe, hsmul]
  rw [add_apply, smul_apply, neg_one_smul,
    sub_eq_add_neg]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma palatiniWEndo_eq_covDeriv_add_connectionDifference (g₀ g₁ gc : SmoothRiemannianMetric I M)
    (x : M) (w : TangentSpace I x) :
    Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ gc x w =
      (leviCivitaConnection (I := I) g₀).toFun
          (fun b => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gc :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x w +
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gc :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) w := by
  have hcd := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) g₁ g₀
    (σ := fun b => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gc :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) (x := x)
    (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gc :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯).mdifferentiableAt w
  have hEndo : Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ gc x w =
      (leviCivitaConnection (I := I) g₁).toFun
        (fun b => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gc :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x w := rfl
  rw [hEndo, hcd]
  abel

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma palatiniWEndo_sub_eq (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (w : TangentSpace I x) :
    Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x w - Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x w =
      (leviCivitaConnection (I := I) g₀).toFun
          (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w +
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w := by
  rw [palatiniWEndo_eq_covDeriv_add_connectionDifference (I := I) (M := M) g₀ g₁ g_bg x w,
    palatiniWEndo_eq_covDeriv_add_connectionDifference (I := I) (M := M) g₀ g₁ g₀ x w]
  have hLC : (leviCivitaConnection (I := I) g₀).toFun
      (fun b => palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ b) x w =
      (leviCivitaConnection (I := I) g₀).toFun
          (fun b => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g_bg :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x w -
        (leviCivitaConnection (I := I) g₀).toFun
          (fun b => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x w := by
    have h := palatiniLeviCivita_toFun_sub (I := I) (M := M) g₀
      (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g_bg :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x w
    rw [← h]
    rfl
  have hcd : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
      (palatiniVFSec (I := I) (M := M) g₁ g_bg g₀ x) w =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g_bg :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) w -
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) w := by
    rw [palatiniVFSec_apply, map_sub, sub_apply]
  rw [hLC, hcd]
  abel

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniCotangentToDual_cometricRaise_bdAlpha
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) (om : Tensor0SSpace 1 I x)
    (w : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg)).toSection x) om) w =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₀ x om),
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] := by
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field_toSection]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 0 x _ om]
  rw [show (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg).toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w) : ℝ) =
      Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
          (inverseMetricSharpFib (I := I) g₀ x om)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg).toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)))
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w) from by
    rw [Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]]
  rw [DeTurckRicci.VectorField.interior_product_toModel_eval (I := I) (M := M) (0 + 1) x
    (inverseMetricSharpFib (I := I) g₀ x om)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
        (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w)]
  rw [Tensor.CovGrad.UnitModel.unitModel]
  congr 1
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · refine Fin.cases ?_ (fun j' => j'.elim0) j
    rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem palatiniWEndoInsert_sub_eq_cometricRaise
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg -
        DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g₀ =
      DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
        (palatiniAlpha (I := I) (M := M) g₀ g₁ g_bg) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  apply ContinuousLinearMap.ext
  intro om
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
  rw [palatiniCotangentToDual_cometricRaise_bdAlpha (I := I) (M := M) g₀ g₁ g_bg x om w]
  rw [sub_apply]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g_bg).toSection x) om =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) om from rfl]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g₀ g₁ g₀).toSection x) om =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x) om from rfl]
  have hcot_sub (a b : Tensor0SSpace 1 I x) :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (a - b) w =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) a w - DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) b w :=
    congrArg (fun f : TangentSpace I x →ₗ[ℝ] ℝ => f w)
      (map_sub (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x)) a b)
  rw [hcot_sub]
  rw [Tensor.CovGrad.OperatorField.Calculus.cotangent_slot_apply (I := I) (M := M) x
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g_bg x) om w]
  rw [Tensor.CovGrad.OperatorField.Calculus.cotangent_slot_apply (I := I) (M := M) x
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x) om w]
  have hdual_sub (u v : TangentSpace I x) :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om (u - v) =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om u - DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om v :=
    map_sub (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x) om) u v
  rw [← hdual_sub]
  rw [palatiniWEndo_sub_eq (I := I) (M := M) g₀ g₁ g_bg x w]
  rw [palatiniAlpha, Tensor.CovGrad.unitModel_add, add_apply,
    palatiniAlphaA_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (inverseMetricSharpFib (I := I) g₀ x om) w,
    palatiniAlphaB_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (inverseMetricSharpFib (I := I) g₀ x om) w]
  have hpair_add (u v : TangentSpace I x) :
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om (u + v) =
        g₀.inner x u (inverseMetricSharpFib (I := I) g₀ x om) +
          g₀.inner x v (inverseMetricSharpFib (I := I) g₀ x om) := by
    have hpair (t : TangentSpace I x) :
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om t =
          g₀.inner x t (inverseMetricSharpFib (I := I) g₀ x om) :=
      (inverseMetricSharpFib_inner (I := I) g₀ x om t).symm.trans
        (g₀.symm x (inverseMetricSharpFib (I := I) g₀ x om) t)
    exact (map_add (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x) om) u v).trans
      (congrArg₂ (fun a b : ℝ => a + b) (hpair u) (hpair v))
  exact hpair_add _ _




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

end
