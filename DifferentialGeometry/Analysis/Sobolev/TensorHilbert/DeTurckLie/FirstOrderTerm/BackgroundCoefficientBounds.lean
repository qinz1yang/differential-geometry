module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferenceBounds
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CovariantDerivativeTerm
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.BackgroundDifference

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath (metricPerturbationPath convexPerturbation
  convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem Icc_subset_metricPerturbationPathDomain)
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM metricComparisonDifferenceEndomorphism)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply metricComparisonEndomorphism_eq_diff_add_id)
open DifferentialGeometry.Geometry.Metric (cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def lieFirstOrderLowFixField (g₀ g_bg : SmoothRiemannianMetric I M) :
    Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 3 :=
  letI := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
  ⟨fun x => metricConnectionDifferenceLoweredFib (I := I) g₀ g₀ g_bg x,
    metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₀ g₀ g_bg⟩

def lieFirstOrderLowFix (g₀ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 3 where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ (lieFirstOrderLowFixField (I := I) (M := M) g₀ g_bg)
  hasCompactSupport := HasCompactSupport.of_compactSpace _

private def lieFirstOrderPbLowField (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (gA gB : SmoothRiemannianMetric I M) :
    Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 3 :=
  letI := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
  ⟨fun x => ccBilinConnectionDifferenceLoweredFib (I := I) g₀ P gA gB x,
    ccBilinConnectionDifferenceLoweredFib_contMDiff (I := I) g₀ P gA gB⟩

private def lieFirstOrderPbLow (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (gA gB : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 3 where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ (lieFirstOrderPbLowField (I := I) (M := M) g₀ P gA gB)
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma lieFirstOrder_kappa_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) x m =
      g₁.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₁ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (DifferentialGeometry.Geometry.Connection.metricLoweredConnectionDifferenceField (I := I) g₁ g_bg x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieFirstOrder_connectionDifferenceLowered_unitModel_apply (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x m =
      g₀.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁).toSection x (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (DifferentialGeometry.Geometry.Connection.metricLoweredConnectionDifferenceField (I := I) g₀ g₁ x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieFirstOrder_LowFix_unitModel_apply (g₀ g_bg : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg) x m =
      g₀.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g_bg x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg).toSection x
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (lieFirstOrderLowFixField (I := I) (M := M) g₀ g_bg x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  exact metricConnectionDifferenceLoweredFib_toModel (I := I) g₀ g₀ g_bg x m

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieFirstOrder_PbLow_unitModel_apply (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB) x m =
      ccTensorBilinSymm (I := I) g₀ P x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB).toSection x
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (lieFirstOrderPbLowField (I := I) (M := M) g₀ P gA gB x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  exact ccBilinConnectionDifferenceLoweredFib_toModel (I := I) g₀ P gA gB x m

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
lemma lieFirstOrder_connectionDifference_antisymm (gA gB : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x u v =
      -DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gB gA x u v := by
  have h := DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_cocycle (I := I) gB gA gA x u v
  rw [Parabolic.RicciLinearization.PalatiniDecomposition.palatiniConnectionDifference_self_apply (I := I) (M := M) gA x u v] at h
  exact eq_neg_of_add_eq_zero_left h.symm

def metricConnectionDifferenceLoweredField (g₁ g_bg : SmoothRiemannianMetric I M) :
    Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 3 :=
  letI := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 3
  ⟨fun x => metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x,
    metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₁ g₁ g_bg⟩

def metricConnectionDifferenceLoweredCoefficient (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 0 3 where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ (metricConnectionDifferenceLoweredField (I := I) g₁ g_bg)
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma metricConnectionDifferenceLoweredCoefficient_unitModel_apply
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 3 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg) x m =
      g₁.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg).toSection x
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
        (metricConnectionDifferenceLoweredField (I := I) g₁ g_bg x)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  exact metricConnectionDifferenceLoweredFib_toModel (I := I) g₁ g₁ g_bg x m

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg =
      -deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg := by
  rw [show (-deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg :
        SmoothCcTensor g₀ 0 3) =
      deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg -
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg +
          deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) from by abel]
  apply Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  rw [Parabolic.RicciLinearization.ResidualCoefficient.unitModel_sub_apply (I := I) (M := M) g₀ 3 _ _ x m,
    unitModel_add_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 3 _ _ x m]
  rw [metricConnectionDifferenceLoweredCoefficient_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x m,
    lieFirstOrder_kappa_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x m]
  rw [lieFirstOrder_connectionDifference_antisymm (I := I) (M := M) g₁ g_bg x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))]
  rw [map_neg (g₁.inner x), neg_apply]
  ring

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem lieFirstOrder_kappa_add_decomp (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w) :
    deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg =
      -(metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ + lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg
        + lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀
        + lieFirstOrderPbLow (I := I) (M := M) g₀ P g₀ g_bg) := by
  set S : SmoothCcTensor g₀ 0 3 :=
    metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ + lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg
      + lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀
      + lieFirstOrderPbLow (I := I) (M := M) g₀ P g₀ g_bg with hS_def
  rw [show -S = S - (S + S) from by abel]
  apply Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  rw [Parabolic.RicciLinearization.ResidualCoefficient.unitModel_sub_apply (I := I) (M := M) g₀ 3 S (S + S) x m,
    unitModel_add_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 3 S S x m]
  have hSval : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 S x m =
      g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) +
        g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g_bg x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) +
        ccTensorBilinSymm (I := I) g₀ P x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) +
        ccTensorBilinSymm (I := I) g₀ P x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g_bg x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) := by
    rw [hS_def]
    rw [unitModel_add_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 3 _ _ x m,
      unitModel_add_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 3 _ _ x m,
      unitModel_add_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 3 _ _ x m]
    rw [lieFirstOrder_connectionDifferenceLowered_unitModel_apply (I := I) (M := M) g₀ g₁ x m,
      lieFirstOrder_LowFix_unitModel_apply (I := I) (M := M) g₀ g_bg x m,
      lieFirstOrder_PbLow_unitModel_apply (I := I) (M := M) g₀ P g₁ g₀ x m,
      lieFirstOrder_PbLow_unitModel_apply (I := I) (M := M) g₀ P g₀ g_bg x m]
  have hκval : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
      (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) x m =
      -(g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) +
        g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g_bg x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) +
        ccTensorBilinSymm (I := I) g₀ P x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) +
        ccTensorBilinSymm (I := I) g₀ P x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g_bg x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))) := by
    rw [lieFirstOrder_kappa_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x m]
    rw [htie x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₁ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))]
    have hbg1 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₁ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)) =
        -(DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)) +
          DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g_bg x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))) := by
      rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_cocycle (I := I) g₀ g_bg g₁ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))]
      rw [lieFirstOrder_connectionDifference_antisymm (I := I) (M := M) g_bg g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)),
        lieFirstOrder_connectionDifference_antisymm (I := I) (M := M) g₀ g₁ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))]
      abel
    rw [hbg1]
    rw [map_neg (g₀.inner x), map_neg (ccTensorBilinSymm (I := I) g₀ P x)]
    change -(g₀.inner x _ _) + -(ccTensorBilinSymm (I := I) g₀ P x _ _) = _
    rw [map_add (g₀.inner x), map_add (ccTensorBilinSymm (I := I) g₀ P x)]
    rw [add_apply, add_apply]
    ring
  rw [hκval, hSval]
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem lieFirstOrder_pbLow_raise_eq (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M)
    (Ψc : SmoothCcTensor g₀ 1 2)
    (hΨc : ∀ x : M, Ψc.toSection x = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceFib (I := I) gA gB x) :
    DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
          (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB)) =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Ψc
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field_toSection, DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_toSection]
  apply ContinuousLinearMap.ext
  intro om
  apply ContinuousMultilinearMap.ext
  intro YZ
  set u : TangentSpace I x := inverseMetricSharpFib (I := I) g₀ x om with hu
  set D : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
        (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB)).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) with hDdef
  have hLHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        cometricRaiseSlot0Fib (I := I) g₀ 1 x D) om) YZ =
      ccTensorBilinSymm (I := I) g₀ P x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1)) u := by
    rw [Tensor0SSpace.eval_eq, DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 1 x D om]
    rw [show (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (1 + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om) D YZ : ℝ) =
        Tensor0SSpace.toModel
          (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (1 + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om) D)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k)) from by
      rw [Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]]
    rw [Parabolic.DeTurckRicci.VectorField.interior_product_toModel_eval (I := I) (M := M) (1 + 1) x
      (inverseMetricSharpFib (I := I) g₀ x om) D YZ, ← hu]
    have hum : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
          (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB)) x =
        Tensor0SSpace.toModel D := rfl
    rw [show Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k))) =
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
              (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB)) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1)] from by
      rw [hum]; congr 1; funext k; fin_cases k <;> rfl]
    rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
    rw [show (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
        tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1)] : Fin 3 → E)
        ((finRotate 3) i)) =
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1),
            tangentSpaceModelContinuousLinearEquiv (I := I) x u] from by
      funext i; fin_cases i <;> rfl]
    rw [lieFirstOrder_PbLow_unitModel_apply (I := I) (M := M) g₀ P gA gB x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1),
        tangentSpaceModelContinuousLinearEquiv (I := I) x u]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, ContinuousLinearEquiv.symm_apply_apply]
  have hRHS : Tensor0SSpace.eval
      (((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψc.toSection x).comp
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x)) om) YZ =
      ccTensorBilinSymm (I := I) g₀ P x u
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1)) := by
    rw [Tensor0SSpace.eval_eq]
    rw [ContinuousLinearMap.comp_apply]
    rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψc.toSection x) =
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceFib (I := I) gA gB x) from by rw [hΨc x]]
    rw [DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceFib_apply_eval]
    set om' : Tensor0SSpace 1 I x :=
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x) om with hom'
    rw [show om' (fun _ : Fin 1 => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1)) =
        Tensor0SSpace.toModel om'
          (fun _ : Fin 1 =>
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))) from by
      rw [Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]]
    rw [hom']
    rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x) om =
        cometricRaiseSlot0Fib (I := I) g₀ 0 x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P).toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) om from by
      rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field_toSection]]
    rw [DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 0 x _ om]
    rw [Parabolic.DeTurckRicci.VectorField.interior_product_toModel_eval (I := I) (M := M) 1 x
      (inverseMetricSharpFib (I := I) g₀ x om) _
      (fun _ : Fin 1 => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))]
    rw [← hu]
    rw [show Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P).toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
            (fun _ => tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1)))) =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))] from by
      rw [Tensor.CovGrad.UnitModel.unitModel]; congr 1; funext k; fin_cases k <;> rfl]
    have hunit := Parabolic.RicciLinearization.CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) x u
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))
    change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))] = _ at hunit
    rw [hunit]
    rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ P x u
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))]
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        cometricRaiseSlot0Fib (I := I) g₀ 1 x D) om) YZ =
    Tensor0SSpace.eval
      (((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from Ψc.toSection x).comp
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x)) om) YZ
  rw [hLHS, hRHS]
  exact (ccTensorBilinSymm_symm (I := I) g₀ P x u
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x (YZ 0) (YZ 1))).symm

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_pbLow_eq (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M)
    (Ψc : SmoothCcTensor g₀ 1 2)
    (hΨc : ∀ x : M, Ψc.toSection x = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceFib (I := I) gA gB x) (n : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n
          (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Ψc
            (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)))).toSection x) := by
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n
          (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB)).toSection x)
      = riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
              (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB))).toSection x) :=
        (Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
          (finRotate 3) (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB) n x).symm
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
            (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
                (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB)))).toSection x) :=
        (riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
            (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB)) n x).symm
    _ = riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Ψc
              (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)))).toSection x) := by
        rw [lieFirstOrder_pbLow_raise_eq (I := I) (M := M) g₀ P gA gB Ψc hΨc]

omit [BoundarylessManifold I M] in
private theorem lieFirstOrder_twoFactor_product_bound (g₀ : SmoothRiemannianMetric I M) (a : ℕ) :
    ∃ C2 : ℕ → ℝ, (∀ k, 0 ≤ C2 k) ∧ ∀ k, k ≤ a →
      ∀ (S : SmoothCcTensor g₀ 1 2) (T : SmoothCcTensor g₀ 1 1)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (T.toSection x) ≤ ΛT ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            C2 k * (ΛT ^ 2 * ∑ n ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S‖ ^ 2
                + ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T‖ ^ 2) := by
  have h2A : ∀ k : ℕ, k ≤ a → ∃ c : ℝ, 0 ≤ c ∧
      ∀ (S : SmoothCcTensor g₀ 1 2) (T : SmoothCcTensor g₀ 1 1)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (T.toSection x) ≤ ΛT ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ n ∈ Finset.range (k + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S).toSection x)
                * ∑ l ∈ Finset.range (k + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            c * (ΛT ^ 2 * ∑ n ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S‖ ^ 2
                + ΛS ^ 2 * ∑ l ∈ Finset.range (k + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T‖ ^ 2) := by
    intro k _
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
        (I := I) (M := M) g₀ 1 1 2 1 k
    exact ⟨C, hC_nn, fun S T ΛS ΛT h1 h2 h3 h4 => hC S T ΛS ΛT h1 h2 h3 h4⟩
  obtain ⟨C2, hC2_nn, hC2⟩ := exists_fn_of_forall_exists_bounded a _ h2A
  exact ⟨C2, hC2_nn, hC2⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem lieFirstOrder_cometricRaiseSlot0Field_bounds (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    {δ₀ : ℝ} (P : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_le : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
    (hPball : ∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) :
    (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * max δ₀ 0 ^ 2) ∧
    (∀ l : ℕ, l ≤ a →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))‖ ^ 2 ≤ R ^ 2) := by
  constructor
  · intro x
    have h0 := riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀
      0
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) 0 x
    simp only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] at h0
    rw [h0]
    refine le_trans (riemannianFiberNormSq_ccTensor02Symm_zero_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ P hδ0 hδ x) ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hδmax : δ ≤ max δ₀ 0 := le_trans hδ_le (le_max_left _ _)
    exact pow_le_pow_left₀ hδ0 hδmax 2
  · intro l hl
    rw [DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_iteratedCovGrad_raise_eq (I := I) (M := M) g₀ 0 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)
      l]
    refine le_trans (lieFirstOrder_normSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ P l) ?_
    have h1 := hPball l (by omega)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma lieFirstOrder_normSq_iteratedCovGrad_lowered_eq (g₀ g₁ : SmoothRiemannianMetric I M) (n : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)‖ ^ 2 := by
  rw [DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral, DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ n x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma lieFirstOrder_normSq_iteratedCovGrad_pbLow_eq (g₀ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (gA gB : SmoothRiemannianMetric I M)
    (Ψc : SmoothCcTensor g₀ 1 2)
    (hΨc : ∀ x : M, Ψc.toSection x = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceFib (I := I) gA gB x) (n : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n (lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB)‖ ^ 2 =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Ψc
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)))‖ ^ 2 := by
  rw [DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral, DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_pbLow_eq (I := I) (M := M) g₀ P gA gB Ψc hΨc n x

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_raiseDomDom_eq (g₀ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 3)) (κ' : SmoothCcTensor g₀ 0 3) (n : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ κ'))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + n) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n κ').toSection x) := by
  rw [riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 1
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ κ') n x]
  exact Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
    σ κ' n x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma lieFirstOrder_normSq_iteratedCovGrad_raiseDomDom_eq (g₀ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 3)) (κ' : SmoothCcTensor g₀ 0 3) (n : ℕ) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ κ'))‖ ^ 2 =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 n κ'‖ ^ 2 := by
  rw [DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral, DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_raiseDomDom_eq (I := I) (M := M) g₀ σ κ' n x

omit [I.Boundaryless] in
private theorem lieFirstOrder_operatorFieldApplication12_normSq_le (g₀ : SmoothRiemannianMetric I M)
    (Φ : SmoothCcTensor g₀ 1 2) (W : SmoothCcTensor g₀ 1 1) (q : ℕ)
    (C2q ΛΦ ΛW FΦq FWq : ℝ) (hC2q : 0 ≤ C2q) (hΛΦ : 0 ≤ ΛΦ) (hΛW : 0 ≤ ΛW)
    (hΦ0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (Φ.toSection x) ≤ ΛΦ)
    (hW0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (W.toSection x) ≤ ΛW)
    (hFΦ : ∑ n ∈ Finset.range (q + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n Φ‖ ^ 2 ≤ FΦq)
    (hFW : ∑ l ∈ Finset.range (q + 1), ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l W‖ ^ 2 ≤ FWq)
    (htwo : ∀ (S : SmoothCcTensor g₀ 1 2) (T : SmoothCcTensor g₀ 1 1)
        (ΛS ΛT : ℝ), 0 ≤ ΛS → 0 ≤ ΛT →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (S.toSection x) ≤ ΛS ^ 2) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (T.toSection x) ≤ ΛT ^ 2) →
        MeasureTheory.Integrable
            (fun x => ∑ n ∈ Finset.range (q + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S).toSection x)
                * ∑ l ∈ Finset.range (q + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T).toSection x))
            (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
          (∫ x, (∑ n ∈ Finset.range (q + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
                  ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S).toSection x)
                * ∑ l ∈ Finset.range (q + 1 - n),
                    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T).toSection x))
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
            C2q * (ΛT ^ 2 * ∑ n ∈ Finset.range (q + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n S‖ ^ 2
                + ΛS ^ 2 * ∑ l ∈ Finset.range (q + 1),
                  ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l T‖ ^ 2)) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 q (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Φ W)‖ ^ 2 ≤
      diagonalGridGrowthFactor (E := E) q * (C2q * (ΛW * FΦq + ΛΦ * FWq)) := by
  have hΦ0' : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x (Φ.toSection x) ≤
      (Real.sqrt ΛΦ) ^ 2 := by
    intro x
    rw [Real.sq_sqrt hΛΦ]
    exact hΦ0 x
  have hW0' : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x (W.toSection x) ≤
      (Real.sqrt ΛW) ^ 2 := by
    intro x
    rw [Real.sq_sqrt hΛW]
    exact hW0 x
  obtain ⟨hgi, hgb⟩ := htwo Φ W (Real.sqrt ΛΦ) (Real.sqrt ΛW)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hΦ0' hW0'
  have hkey := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 1 (2 + q)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 q (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Φ W))
    (fun x => diagonalGridGrowthFactor (E := E) q *
      ∑ n ∈ Finset.range (q + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n Φ).toSection x)
          * ∑ l ∈ Finset.range (q + 1 - n),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l W).toSection x))
    (hgi.const_mul (diagonalGridGrowthFactor (E := E) q))
    (fun x =>
      DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ q 1 1 2 Φ W x)
  refine le_trans hkey ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) q)
  refine le_trans hgb ?_
  refine mul_le_mul_of_nonneg_left ?_ hC2q
  rw [Real.sq_sqrt hΛΦ, Real.sq_sqrt hΛW]
  have e1 := mul_le_mul_of_nonneg_left hFΦ hΛW
  have e2 := mul_le_mul_of_nonneg_left hFW hΛΦ
  exact add_le_add e1 e2

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma lieFirstOrder_riemannianFiberNormSq_pbLow_le
    (g₀ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (gA gB : SmoothRiemannianMetric I M) (Ψc : SmoothCcTensor g₀ 1 2)
    (hΨc : ∀ x : M, Ψc.toSection x = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceFib (I := I) gA gB x)
    (ΛΨ ΛW : ℝ) (hΛΨ : 0 ≤ ΛΨ)
    (hΨ0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
      (Ψc.toSection x) ≤ ΛΨ)
    (hW0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
      ((DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x) ≤ ΛW)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
      ((lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB).toSection x) ≤ ΛΨ * ΛW := by
  have h := lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_pbLow_eq
    (I := I) (M := M) g₀ P gA gB Ψc hΨc 0 x
  simp only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] at h
  have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
      ((lieFirstOrderPbLow (I := I) (M := M) g₀ P gA gB).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
        ((DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2 Ψc
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))).toSection x) := h
  rw [h2, DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_toSection]
  refine le_trans (DifferentialGeometry.Geometry.Connection.OperatorField.riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1 1 2 x
    (show TensorRSSpace 1 2 I x from Ψc.toSection x)
    (show TensorRSSpace 1 1 I x from
      (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)).toSection x)) ?_
  exact mul_le_mul (hΨ0 x) (hW0 x)
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 1 x _) hΛΨ

private lemma lieFirstOrder_fourTerm_le {u v w A B C D : ℝ}
    (h1 : u ≤ 2 * v + 2 * D) (h2 : v ≤ 2 * w + 2 * C)
    (h3 : w ≤ 2 * A + 2 * B) :
    u ≤ 8 * A + 8 * B + 4 * C + 2 * D := by
  linarith only [h1, h2, h3]

lemma lieFirstOrder_weighted_four_term_le {A B C D A' B' C' D' : ℝ}
    (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C') (hD : D ≤ D') :
    8 * A + 8 * B + 4 * C + 2 * D ≤ 8 * A' + 8 * B' + 4 * C' + 2 * D' := by
  linarith only [hA, hB, hC, hD]

private theorem lieFirstOrder_loweredConnectionDifference_bounds (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
              (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Λcd, Fcd, hΛcd_nn, hFcd_nn, hcd⟩ :=
    lieFirstOrder_connectionDifference_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨Λlow, hΛlow_nn, hΛlow⟩ :=
    Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 0 3
      (lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg)
  obtain ⟨Λfx, hΛfx_nn, hΛfx⟩ :=
    Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor (I := I) (M := M) g₀ 1 2
      (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)
  obtain ⟨C2b, hC2b_nn, hC2b⟩ := lieFirstOrder_twoFactor_product_bound (I := I) (M := M) g₀ a
  set nQ : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * max δ₀ 0 ^ 2 with hnQ_def
  have hnQ_nn : 0 ≤ nQ := by exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  set FB : ℕ → ℝ := fun i => ∑ q ∈ Finset.range (i + 1),
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg)‖ ^ 2
    with hFB_def
  have hFB_nn : ∀ i, 0 ≤ FB i := fun i => Finset.sum_nonneg fun q _ => sq_nonneg _
  set Ffx : ℕ → ℝ := fun q => ∑ l ∈ Finset.range (q + 1),
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)‖ ^ 2
    with hFfx_def
  have hFfx_nn : ∀ q, 0 ≤ Ffx q := fun q => Finset.sum_nonneg fun l _ => sq_nonneg _
  set FC : ℕ → ℝ := fun i => ∑ q ∈ Finset.range (i + 1),
    diagonalGridGrowthFactor (E := E) q * (C2b q * (nQ * Fcd q + Λcd * (((q : ℝ) + 1) * R ^ 2)))
    with hFC_def
  have hFC_nn : ∀ i, 0 ≤ FC i := by
    intro i
    refine Finset.sum_nonneg fun q _ => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) q)
      (mul_nonneg (hC2b_nn q) (add_nonneg (mul_nonneg hnQ_nn (hFcd_nn q))
        (mul_nonneg hΛcd_nn (mul_nonneg (add_nonneg (Nat.cast_nonneg q) zero_le_one) (sq_nonneg R)))))
  set FD : ℕ → ℝ := fun i => ∑ q ∈ Finset.range (i + 1),
    diagonalGridGrowthFactor (E := E) q * (C2b q * (nQ * Ffx q + Λfx * (((q : ℝ) + 1) * R ^ 2)))
    with hFD_def
  have hFD_nn : ∀ i, 0 ≤ FD i := by
    intro i
    refine Finset.sum_nonneg fun q _ => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) q)
      (mul_nonneg (hC2b_nn q) (add_nonneg (mul_nonneg hnQ_nn (hFfx_nn q))
        (mul_nonneg hΛfx_nn (mul_nonneg (add_nonneg (Nat.cast_nonneg q) zero_le_one) (sq_nonneg R)))))
  refine ⟨8 * Λcd + 8 * Λlow + 4 * (Λcd * nQ) + 2 * (Λfx * nQ),
    fun i => 8 * Fcd i + 8 * FB i + 4 * FC i + 2 * FD i,
    add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg (by norm_num) hΛcd_nn)
          (mul_nonneg (by norm_num) hΛlow_nn))
        (mul_nonneg (by norm_num) (mul_nonneg hΛcd_nn hnQ_nn)))
      (mul_nonneg (by norm_num) (mul_nonneg hΛfx_nn hnQ_nn)),
    fun i => add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg (by norm_num) (hFcd_nn i))
          (mul_nonneg (by norm_num) (hFB_nn i)))
        (mul_nonneg (by norm_num) (hFC_nn i)))
      (mul_nonneg (by norm_num) (hFD_nn i)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hWB0, hWBL2⟩ :=
    lieFirstOrder_cometricRaiseSlot0Field_bounds (I := I) (M := M) g₀ a P hδ_le hδ0 hδ hPball
  obtain ⟨hcd0, hcdL2⟩ := hcd g₁ P htie hδ_le hδ0 hδ hPball
  have hκeq := lieFirstOrder_kappa_add_decomp (I := I) (M := M) g₀ g₁ g_bg P htie
  have hΨcC : ∀ x : M, (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x := fun x => rfl
  have hΨcD : ∀ x : M, (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg).toSection x =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceFib (I := I) g₀ g_bg x := fun x => rfl
  have hWBsum : ∀ q : ℕ, q ≤ a →
      ∑ l ∈ Finset.range (q + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P))‖ ^ 2 ≤ ((q : ℝ) + 1) * R ^ 2 := by
    intro q hq
    refine le_trans (Finset.sum_le_sum fun l hl =>
      hWBL2 l (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) hq)) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact le_refl _
  refine ⟨?_, ?_⟩
  · intro x
    have hsec : (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x =
        -((metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ + lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg
          + lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀
          + lieFirstOrderPbLow (I := I) (M := M) g₀ P g₀ g_bg).toSection x) := by
      rw [hκeq, SmoothCcTensor.toSection_neg]
      rfl
    rw [hsec, DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_neg_fib (I := I) (M := M) g₀ 0 3 x]
    have h1 := DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 0 3
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ + lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg
        + lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀)
      (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₀ g_bg) x
    have h2 := DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 0 3
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ + lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg)
      (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀) x
    have h3 := DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_toSection_add_le (I := I) (M := M) g₀ 0 3
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) (lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg) x
    have hA0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
        ((metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁).toSection x) ≤ Λcd := by
      have h := metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ 0 x
      simp only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] at h
      calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁).toSection x)
          = riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
              ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) := h
        _ ≤ Λcd := hcd0 x
    have hB0 := hΛlow x
    have hC0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
        ((lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀).toSection x) ≤ Λcd * nQ := by
      exact lieFirstOrder_riemannianFiberNormSq_pbLow_le (I := I) (M := M) g₀ P g₁ g₀
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) hΨcC Λcd nQ hΛcd_nn hcd0 hWB0 x
    have hD0 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
        ((lieFirstOrderPbLow (I := I) (M := M) g₀ P g₀ g_bg).toSection x) ≤ Λfx * nQ := by
      exact lieFirstOrder_riemannianFiberNormSq_pbLow_le (I := I) (M := M) g₀ P g₀ g_bg
        (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg) hΨcD Λfx nQ hΛfx_nn hΛfx hWB0 x
    exact le_trans (lieFirstOrder_fourTerm_le h1 h2 h3)
      (lieFirstOrder_weighted_four_term_le hA0 hB0 hC0 hD0)
  · intro i hi
    have hstep : ∀ q ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
          (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤
        8 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 +
          8 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg)‖ ^ 2 +
          4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
            (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀)‖ ^ 2 +
          2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
            (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₀ g_bg)‖ ^ 2 := by
      intro q _
      have hnorm : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
          (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 =
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ + lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg
              + lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀
              + lieFirstOrderPbLow (I := I) (M := M) g₀ P g₀ g_bg)‖ ^ 2 := by
        rw [hκeq, iteratedCovGrad_neg, norm_neg]
      rw [hnorm]
      have k1 := DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 3 q
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ + lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg
          + lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀)
        (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₀ g_bg)
      have k2 := DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 3 q
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁ + lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg)
        (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀)
      have k3 := DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_normSq_iteratedCovGrad_add_le (I := I) (M := M) g₀ 0 3 q
        (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) (lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg)
      exact lieFirstOrder_fourTerm_le k1 k2 k3
    refine le_trans (Finset.sum_le_sum hstep) ?_
    have hsplit : ∑ q ∈ Finset.range (i + 1),
        (8 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 +
          8 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg)‖ ^ 2 +
          4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
            (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀)‖ ^ 2 +
          2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
            (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₀ g_bg)‖ ^ 2) =
        8 * ∑ q ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 +
          8 * ∑ q ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
              (lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg)‖ ^ 2 +
          4 * ∑ q ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
              (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀)‖ ^ 2 +
          2 * ∑ q ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
              (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₀ g_bg)‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hBsum : ∑ q ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
          (lieFirstOrderLowFix (I := I) (M := M) g₀ g_bg)‖ ^ 2 ≤ FB i := le_rfl
    have hAsum : ∑ q ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2 ≤ Fcd i := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ =>
        lieFirstOrder_normSq_iteratedCovGrad_lowered_eq (I := I) (M := M) g₀ g₁ q)) ?_
      exact hcdL2 i hi
    have hCsum : ∑ q ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
          (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₁ g₀)‖ ^ 2 ≤ FC i := by
      rw [hFC_def]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq_le : q ≤ a := Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) hi
      rw [lieFirstOrder_normSq_iteratedCovGrad_pbLow_eq (I := I) (M := M) g₀ P g₁ g₀
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) hΨcC q]
      exact lieFirstOrder_operatorFieldApplication12_normSq_le (I := I) (M := M) g₀ (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)) q
        (C2b q) Λcd nQ (Fcd q) (((q : ℝ) + 1) * R ^ 2)
        (hC2b_nn q) hΛcd_nn hnQ_nn hcd0 hWB0 (hcdL2 q hq_le) (hWBsum q hq_le)
        (hC2b q hq_le)
    have hDsum : ∑ q ∈ Finset.range (i + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
          (lieFirstOrderPbLow (I := I) (M := M) g₀ P g₀ g_bg)‖ ^ 2 ≤ FD i := by
      rw [hFD_def]
      refine Finset.sum_le_sum fun q hq => ?_
      have hq_le : q ≤ a := Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hq)) hi
      rw [lieFirstOrder_normSq_iteratedCovGrad_pbLow_eq (I := I) (M := M) g₀ P g₀ g_bg
        (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg) hΨcD q]
      refine lieFirstOrder_operatorFieldApplication12_normSq_le (I := I) (M := M) g₀
        (lieFirstOrderFixCd (I := I) (M := M) g₀ g_bg)
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)) q
        (C2b q) Λfx nQ (Ffx q) (((q : ℝ) + 1) * R ^ 2)
        (hC2b_nn q) hΛfx_nn hnQ_nn hΛfx hWB0 le_rfl (hWBsum q hq_le)
        (hC2b q hq_le)
    exact lieFirstOrder_weighted_four_term_le hAsum hBsum hCsum hDsum

theorem metricConnectionDifferenceLoweredCoefficient_jetL2_ballUniform
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 q
              (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤ F i) := by
  obtain ⟨Λ, F, hΛ_nn, hF_nn, hker⟩ :=
    lieFirstOrder_loweredConnectionDifference_bounds (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  refine ⟨Λ, F, hΛ_nn, hF_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hker0, hkerL2⟩ := hker g₁ P htie hδ_le hδ0 hδ hPball
  have hsign := metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa
    (I := I) (M := M) g₀ g₁ g_bg
  refine ⟨fun x => ?_, fun i hi => ?_⟩
  · have hsec :
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg).toSection x =
          -((deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x) := by
      rw [hsign, SmoothCcTensor.toSection_neg]
      rfl
    rw [hsec, DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_neg_fib (I := I) (M := M) g₀ 0 3 x]
    exact hker0 x
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) (hkerL2 i hi)
    rw [hsign, iteratedCovGrad_neg, norm_neg]

theorem lieFirstOrder_backgroundCoefficient_bounds (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
            ((deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg).toSection x) ≤ Λ) ∧
        (∀ i : ℕ, i ≤ a →
          ∑ q ∈ Finset.range (i + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 q
              (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2 ≤ F i) := by
  classical
  obtain ⟨Λκ, Fκ, hΛκ_nn, hFκ_nn, hκ⟩ :=
    lieFirstOrder_loweredConnectionDifference_bounds (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  obtain ⟨Λsf, Fsf, hΛsf_nn, hFsf_nn, hsf⟩ :=
    DifferentialGeometry.Analysis.Sobolev.lieFirstOrder_sharpFlat_bounds (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨C2b, hC2b_nn, hC2b⟩ := lieFirstOrder_twoFactor_product_bound (I := I) (M := M) g₀ a
  refine ⟨Λκ * Λsf,
    fun i => ∑ q ∈ Finset.range (i + 1),
      diagonalGridGrowthFactor (E := E) q * (C2b q * (Λsf * Fκ q + Λκ * Fsf q)),
    mul_nonneg hΛκ_nn hΛsf_nn,
    fun i => Finset.sum_nonneg fun q _ => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) q)
      (mul_nonneg (hC2b_nn q) (add_nonneg (mul_nonneg hΛsf_nn (hFκ_nn q))
        (mul_nonneg hΛκ_nn (hFsf_nn q)))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ hPball
  obtain ⟨hκ0, hκL2⟩ := hκ g₁ P htie hδ_le hδ0 hδ hPball
  obtain ⟨hsf0, hsfL2⟩ := hsf g₁ P htie hδ_le hδ0 hδ hPball
  have hdef : deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
        (sharpFlatEndoCc (I := I) g₀ g₁) := rfl
  have hA0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
      ((DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
          (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))).toSection x) ≤ Λκ := by
    intro x
    have h := lieFirstOrder_riemannianFiberNormSq_iteratedCovGrad_raiseDomDom_eq (I := I) (M := M) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
      (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) 0 x
    simp only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] at h
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
              (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))).toSection x)
        = riemannianFiberNormSq (I := I) (M := M) g₀ 0 3 x
            ((deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg).toSection x) := h
      _ ≤ Λκ := hκ0 x
  have hAL2 : ∀ q : ℕ, q ≤ a →
      ∑ n ∈ Finset.range (q + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
              (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))‖ ^ 2 ≤ Fκ q := by
    intro q hq
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ =>
      lieFirstOrder_normSq_iteratedCovGrad_raiseDomDom_eq (I := I) (M := M) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg) n)) ?_
    exact hκL2 q hq
  refine ⟨?_, ?_⟩
  · intro x
    rw [hdef, DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_toSection]
    refine le_trans (DifferentialGeometry.Geometry.Connection.OperatorField.riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1 1 2 x
      (show TensorRSSpace 1 2 I x from
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))).toSection x)
      (show TensorRSSpace 1 1 I x from (sharpFlatEndoCc (I := I) g₀ g₁).toSection x)) ?_
    exact mul_le_mul (hA0 x) (hsf0 x)
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 1 x _) hΛκ_nn
  · intro i hi
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_le : q ≤ a := by have := Finset.mem_range.mp hq; omega
    rw [hdef]
    exact lieFirstOrder_operatorFieldApplication12_normSq_le (I := I) (M := M) g₀
      (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
          (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
      (sharpFlatEndoCc (I := I) g₀ g₁) q
      (C2b q) Λκ Λsf (Fκ q) (Fsf q)
      (hC2b_nn q) hΛκ_nn hΛsf_nn hA0 hsf0 (hAL2 q hq_le) (hsfL2 q hq_le)
      (hC2b q hq_le)

end DifferentialGeometry.Analysis.Sobolev

end
