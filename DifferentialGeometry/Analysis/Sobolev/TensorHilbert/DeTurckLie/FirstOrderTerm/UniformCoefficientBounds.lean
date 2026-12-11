module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.JetBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.UniformProduct
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.UniformSecondOrder

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private abbrev jet
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (W : SmoothCcTensor g r s) : ℝ :=
  ∑ i ∈ Finset.range n,
    ‖CovariantGradient.iteratedCovGrad (I := I) g r s i W‖ ^ 2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
private theorem conn_self_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g g x u v = 0 := by
  have h := DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_cocycle (I := I) g g g x u v
  have h' : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g g x u v +
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g g x u v =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g g x u v + 0 := by
    rw [add_zero]
    exact h.symm
  exact add_left_cancel h'

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
private theorem conn_antisymm
    (gA gB : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x u v =
      -DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gB gA x u v := by
  have h := DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_cocycle (I := I) gB gA gA x u v
  rw [conn_self_zero (I := I) (M := M) gA x u v] at h
  exact eq_neg_of_add_eq_zero_left h.symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem fix_eq_neg
    (g₀ gB : SmoothRiemannianMetric I M) :
    lieFirstOrderFixCd (I := I) (M := M) g₀ gB =
      -(ConnectionDifference.connectionDifferenceSection (I := I) gB g₀) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_neg, ContMDiffSection.coe_neg, Pi.neg_apply]
  change ConnectionDifference.connectionDifferenceFib (I := I) g₀ gB x =
    -(ConnectionDifference.connectionDifferenceFib (I := I) gB g₀ x)
  apply ContinuousLinearMap.ext
  intro om
  apply ContinuousMultilinearMap.ext
  intro YZ
  change Tensor0SSpace.eval
      ((ConnectionDifference.connectionDifferenceFib (I := I) g₀ gB x) om) YZ =
    Tensor0SSpace.eval
      ((-(ConnectionDifference.connectionDifferenceFib (I := I) gB g₀ x) : TensorRSSpace 1 2 I x) om) YZ
  rw [Tensor0SSpace.eval_eq]
  rw [ConnectionDifference.connectionDifferenceFib_apply_eval]
  rw [show (-(ConnectionDifference.connectionDifferenceFib (I := I) gB g₀ x) : TensorRSSpace 1 2 I x) om =
      -((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        ConnectionDifference.connectionDifferenceFib (I := I) gB g₀ x) om) from rfl,
    Tensor0SSpace.eval_neg, Tensor0SSpace.eval_eq, ConnectionDifference.connectionDifferenceFib_apply_eval,
    conn_antisymm (I := I) (M := M) g₀ gB x (YZ 0) (YZ 1)]
  rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply (I := I) om
      (-DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gB g₀ x (YZ 0) (YZ 1)),
    ← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply (I := I) om
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gB g₀ x (YZ 0) (YZ 1)),
    map_neg]

theorem exists_uniform_lieFirstOrderFixCd_jet_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ F : ℝ, 0 ≤ F ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ →
        (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
            (lieFirstOrderFixCd (I := I) (M := M) g₀ gBase)‖ ^ 2) ≤ F ^ 2 := by
  obtain ⟨F, hF, hfix⟩ :=
    exists_uniform_connectionDifferenceSection_jet_two_bound (E := E) (H := H) (I := I) (M := M) hDim gBase hΛ
  refine ⟨F, hF, ?_⟩
  intro g₀ hEq hjet1 hjet2 hjet3
  rw [fix_eq_neg (I := I) (M := M) g₀ gBase]
  simpa only [iteratedCovGrad_neg, norm_neg] using
    hfix g₀ hEq hjet1 hjet2 hjet3

theorem exists_uniform_deTurckLieTraceCoeffPiece_jet_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g₀ : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ →
        ∀ (g₁ : SmoothRiemannianMetric I M)
          (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
          (Ψ : SmoothCcTensor g₀ 1 2) (T Q : ℝ),
          0 ≤ T → 0 ≤ Q →
          (∑ i ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
              (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ)‖ ^ 2) ≤
              T ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i Ψ‖ ^ 2) ≤ Q ^ 2 →
          (∑ i ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
              (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ σ ρ Ψ)‖ ^ 2) ≤
            (C * T *
              (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * Q)) ^ 2 := by
  classical
  obtain ⟨C, hC, happ⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (E := E) (H := H) (I := I) (M := M) hDim gBase hΛ 3 4 2
  refine ⟨C, hC, ?_⟩
  intro g₀ hEq hjet1 hjet2 g₁ σ ρ Ψ T Q hT hQ hTrace hΨ
  let S : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hSlot : jet (I := I) (M := M) g₀ 3 4 3
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ)) ≤
      (S * Q) ^ 2 := by
    simpa only [S, Calculus.CovariantDerivative.OperatorApplication.slotExtendIter, Nat.reduceAdd] using
      Parabolic.RicciLinearization.slotIter_h2b (I := I) (M := M) g₀ 1 2 2 Ψ Q hΨ
  have hApp := happ g₀ hEq hjet1 hjet2
    (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ)
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))
    T (S * Q) hT (mul_nonneg hS hQ) hTrace hSlot
  calc
    _ = jet (I := I) (M := M) g₀ 3 2 3
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
          (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 Ψ))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [deTurckLieTraceCoeffPiece, Tensor.CovGrad.Permutation.iteratedCovGrad_reindexCoefficientInputSlots,
        Tensor.CovGrad.Permutation.norm_reindexCoefficientInputSlots_eq]
    _ ≤ (C * T * (S * Q)) ^ 2 := hApp
    _ = (C * T *
        (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2) * Q)) ^ 2 := by
      rfl

end DifferentialGeometry.Analysis.Sobolev

end
