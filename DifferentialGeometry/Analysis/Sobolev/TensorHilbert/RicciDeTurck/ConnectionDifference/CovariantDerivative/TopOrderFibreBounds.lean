module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TopOrder.Transport

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.Perturbation (metricCauchySchwarzBound)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev (ccTensorBilinSymm ccTensorBilinSymm_contMDiff ccTensorBilinSymm_apply ccTensorBilinSymm_symm)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction (smoothCcTensorBilinForm ccTensorBilin_apply ccTensorModel)
open DifferentialGeometry.Geometry.TensorField.Mixed (ccTensorMultilinear)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem covGradConnectionDifferenceSection_perOrder_riemannianFiberNormSq_topOrderSeparated
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 1 + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 (2 + 1) i
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))).toSection x) ≤
          Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x) +
          Kc i * Sobolev.boundedFactorGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x)) (i + 1) (i + 3) := by
  classical
  obtain ⟨Kt0, hKt0_nn, Kc0, hKc0_nn, hbot⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_topOrderSeparated_le (I := I) (M := M) g₀ hδ₀
  refine ⟨2 * Kt0, mul_nonneg (by norm_num) hKt0_nn,
    fun i => 2 * Kc0 (i + 1) * ((i + 1 : ℕ) : ℝ),
    fun i => mul_nonneg (mul_nonneg (by norm_num) (hKc0_nn (i + 1))) (Nat.cast_nonneg (i + 1)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ i x
  rw [Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db (I := I) (M := M) g₀ 1 2 i
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) x]
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l P).toSection x) with hb
  set A : ℝ := riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (i + 2)) x
    ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 2) P).toSection x) with hA
  have heng := hbot g₁ P htie hδ_le hδ0 hδ (i + 1) x
  set Hd : SmoothCcTensor g₀ 1 (2 + (i + 1)) :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + (i + 1))
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (raisedKoszul (I := I) g₀ g₁))
      (sharpFlatEndoCc (I := I) g₀ g₁)
  have hhead : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (i + 1)) x (Hd.toSection x) ≤
      Kt0 * A := heng.1
  have hrem := heng.2
  have hsplit : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (i + 1)) x (Hd.toSection x) +
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) -
          Hd).toSection x) := by
    have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
      (Hd.toSection x)
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) -
        Hd).toSection x)
    have key :
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x =
          Hd.toSection x +
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) -
              Hd).toSection x := by
      simp only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
      abel
    rw [key]
    exact hadd
  have hrem_reshaped : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) -
        Hd).toSection x) ≤
      Kc0 (i + 1) * (((i + 1 : ℕ) : ℝ) * Sobolev.boundedFactorGridWindow
        b (i + 1) (i + 3)) := by
    refine le_trans hrem ?_
    refine mul_le_mul_of_nonneg_left ?_ (hKc0_nn (i + 1))
    exact Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TopOrder.connectionDifferenceResidualGridSum_le_boundedFactorGridWindow b
      (fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _) (i + 1)
  have hcombined : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + (i + 1)) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 (i + 1) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
      2 * (Kt0 * A) +
      2 * (Kc0 (i + 1) * (((i + 1 : ℕ) : ℝ) * Sobolev.boundedFactorGridWindow
        b (i + 1) (i + 3))) := by
    linarith [hsplit, hhead, hrem_reshaped]
  refine le_trans hcombined (le_of_eq ?_)
  ring

end DifferentialGeometry.Analysis.Sobolev
