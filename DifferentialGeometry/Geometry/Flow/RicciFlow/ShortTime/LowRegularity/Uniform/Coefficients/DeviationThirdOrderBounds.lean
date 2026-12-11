module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.UniformInverseMetricDifferenceSlotCoefficientBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.PathBounds

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Topology ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis (norm_sq_add_le norm_sq_sub_le)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem phi_dev_h3_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T T' : SmoothCcTensor g 0 2)
          {δ : ℝ} (_hδ_lt : δ < 1)
          (hδ : gFibreOpBound g (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
          {δ' : ℝ} (_hδ'_lt : δ' < 1)
          (hδ' : gFibreOpBound g (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T') δ')
          {R : ℝ}, 0 ≤ R → R ≤ ρ →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T'‖ ≤ R →
          ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
            (∀ x : M,
              riemannianFiberNormSq (I := I) (M := M) g 4 2 x
                  ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g).toSection x) ≤
                (C * R) ^ 2) ∧
              (∑ i ∈ Finset.range 4,
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i
                  (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g
                      (metricPerturbationPath (I := I) g T T' hδ hδ' s) -
                    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g)‖ ^ 2) ≤
                (C *
                  (‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ +
                    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T'‖)) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, h⟩ :=
    exists_principalDefect_path_bound (I := I) (M := M) gBase
      (exists_uniform_inverseMetricDifferenceSlotCoefficient_secondOrder_bound
        (I := I) (M := M) hDim gBase hΛ)
      (exists_uniform_inverseMetricDifferenceSlotCoefficient_thirdOrder_bound (I := I) (M := M) hDim gBase hΛ)
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro g hEq hjet T T' δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT' s hs0 hs1
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g T T' hδ hδ' s
  let DTHs : SmoothCcTensor g 4 2 :=
    traceHessianCoeff (I := I) (M := M) g g₁ -
      traceHessianCoeff (I := I) (M := M) g g
  let DRs : SmoothCcTensor g 4 2 :=
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g₁ -
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g g
  let Dev : SmoothCcTensor g 4 2 :=
    deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g₁ -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
  let ρA : Equiv.Perm (Fin 4) :=
    traceHessianSlotPerm⁻¹ * DeTurckLie.deTurckLieSecondOrderDivSlotPermA
  let ρAT : Equiv.Perm (Fin 4) :=
    traceHessianSlotPerm⁻¹ * DeTurckLie.deTurckLieSecondOrderDivSlotPermATranspose
  have hdev_eq : Dev =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρA +
        DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 DTHs ρAT -
          (DRs + DRs) := by
    dsimp [Dev, DTHs, DRs]
    rw [deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g g₁,
      deTurckMetricPrincipalDefectTotal_eq_reindex (I := I) (M := M) g g,
      reindexCoefficientInputSlots_sub g _ _ ρA,
      reindexCoefficientInputSlots_sub g _ _ ρAT]
    abel
  have hdev := h g hEq hjet T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT' hs0 hs1
  exact ⟨hdev.1, hdev.2.2⟩

theorem phi_dev_h3_uniform._proof_1_2 {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i : ℕ) (hi4 : i < 4) : ¬ i + 1 ≤ 4 → False :=
  fun h => h (Nat.succ_le_of_lt hi4)

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients

end
