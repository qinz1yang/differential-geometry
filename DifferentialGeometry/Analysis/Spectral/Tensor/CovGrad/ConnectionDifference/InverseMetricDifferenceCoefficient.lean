module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.ContractionJetTower

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS
open DifferentialGeometry.Geometry.Metric.Perturbation
  (metricCauchySchwarzBound)

section NormedSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

def inverseMetricDifferenceSlotCoefficient (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M => TensorRSSpace.ofCLM (metricComparisonDifferenceSlotEndo (I := I) g₀ g₁ x)
      contMDiff_toFun := gInvDiffSlotEndo_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

def inverseMetricDifferenceCoefficientFamily (g₀ g₁ : SmoothRiemannianMetric I M) :
    ∀ r : ℕ, SmoothCcTensor g₀ (r + 0) (r + 0) :=
  fun r => match r with
    | 2 => inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁
    | _ => 0

end NormedSpaceModel

section InnerProductSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [BoundarylessManifold I M] [I.Boundaryless] in
theorem inverseMetricDifferenceCoefficientFamily_iteratedCovGrad_singleSum_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (x₀ : M) (W : SmoothCcTensor g₀ 0 2) (a : ℕ) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + a) x₀
        ((iteratedCovGrad g₀ 0 2 a
          ((fixedCoeffDiffOp (I := I) (M := M) g₀
            (inverseMetricDifferenceCoefficientFamily (I := I) g₀ g₁)).op 0 2 W)).toSection x₀) ≤
      ((4 : ℝ) ^ a * Calculus.CovariantDerivative.BilinearLeibniz.gridWindowSum
          (fixedCoeffDiffOp (I := I) (M := M) g₀
            (inverseMetricDifferenceCoefficientFamily (I := I) g₀ g₁)).kappa 0 2 a) *
        ∑ q ∈ Finset.range (a + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + q) x₀
            ((iteratedCovGrad g₀ 0 2 q W).toSection x₀) :=
  fixedCoeffDiffOp_iteratedCovGrad_singleSum_le (I := I) (M := M) g₀
    (inverseMetricDifferenceCoefficientFamily (I := I) g₀ g₁) x₀ 2 W a

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem covGrad_inverseMetricDifferenceSlotCoefficient_toSection_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (covGrad (I := I) (M := M) g₀ 2 2 (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x =
      Reindexing.CovariantSlot.covGradBundleEquiv (I := I) (M := M) 2 2 x
        (tensorRSCovariantDerivative I M 2 2 (leviCivitaConnection (I := I) g₀)
          (fun y : M => (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁).toSection y) x) :=
  covGrad_toSection_apply (I := I) (M := M) g₀ 2 2 (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁) x

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem covGrad_inverseMetricDifferenceSlotCoefficient_leibniz
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (w : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, (fun x : M => Tensor0SSpace 2 I x)⟯)
    (x : M) (v : TangentSpace I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorCovDerivAt (I := I) (M := M) g₀ 2 2
          (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁) x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) (w x) =
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)
        (fun y => metricComparisonDifferenceSlotEndo (I := I) g₀ g₁ y (w y)) x v -
      metricComparisonDifferenceSlotEndo (I := I) g₀ g₁ x
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀) w x v) := by
  rw [tensorCovDerivAt_def, ContinuousLinearEquiv.symm_apply_apply]
  exact tensorRSCovariantDerivative_apply I M 2 2 (leviCivitaConnection (I := I) g₀)
    (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁).toSection w x v

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem covGrad_inverseMetricDifferenceSlotCoefficient_leibniz_value
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x)
    (D : Tensor0SSpace 2 I x) :
    ∃ w : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, (fun x : M => Tensor0SSpace 2 I x)⟯,
      w x = D ∧
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          tensorCovDerivAt (I := I) (M := M) g₀ 2 2
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁) x
              (tangentSpaceModelContinuousLinearEquiv (I := I) x v)) D =
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)
          (fun y => metricComparisonDifferenceSlotEndo (I := I) g₀ g₁ y (w y)) x v -
        metricComparisonDifferenceSlotEndo (I := I) g₀ g₁ x
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀) w x v) := by
  obtain ⟨w, hw⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Tensor0SModel 2 ℝ E) (V := fun y : M => Tensor0SSpace 2 I y)
    (n := (⊤ : ℕ∞)) x D
  refine ⟨w, hw, ?_⟩
  rw [← hw, tensorCovDerivAt_def, ContinuousLinearEquiv.symm_apply_apply]
  exact tensorRSCovariantDerivative_apply I M 2 2 (leviCivitaConnection (I := I) g₀)
    (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁).toSection w x v

end InnerProductSpaceModel

end Spectral
end Analysis
end DifferentialGeometry

end
