module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2PointwiseUniform
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds.Class
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.MorreySecondDerivative
public import DifferentialGeometry.Geometry.Curvature.Bounds.JetDifference
public import DifferentialGeometry.Analysis.Spectral.CurvatureActionBounds

@[expose] public section

noncomputable section

open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open _root_.Bundle _root_.Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Metric.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

structure MetricPerturbationRealizationParameters where
  threshold : ℝ
  radius : ℝ

structure HasUniformMetricPerturbationRealization
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ)
    (R : MetricPerturbationRealizationParameters) : Prop where
  threshold_nonneg : 0 ≤ R.threshold
  threshold_le_third : R.threshold ≤ 1 / 3
  threshold_lt : R.threshold < 1
  radius_pos : 0 < R.radius
  realize : ∀ (g : SmoothRiemannianMetric I M),
    MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
    (∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
    ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1) T‖ ≤ R.radius →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) R.threshold

noncomputable def metricPerturbationRealizationParameters
    (gBase : SmoothRiemannianMetric I M) (Λ Kb₀ Kb₁ : ℝ) : MetricPerturbationRealizationParameters where
  threshold := deTurckRemainderContractionThreshold (Module.finrank ℝ E)
  radius := actionRealizationRadius (DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyTwoC (I := I) (M := M) gBase Λ)
    (curvatureActionRankTwoConstant (Module.finrank ℝ E) Λ Kb₀ Kb₁)
    (Module.finrank ℝ E)

theorem has_uniform_metric_perturbation_realization
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ Kb₀ Kb₁ : ℝ}
    (hΛ : 1 ≤ Λ)
    (hKb₀_nonneg : 0 ≤ Kb₀)
    (hKb₀ : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (leviCivitaConnection (I := I) gBase) x v w u)
          (riemannOp (leviCivitaConnection (I := I) gBase) x v w u) ≤
        Kb₀ * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hKb₁_nonneg : 0 ≤ Kb₁)
    (hKb₁ : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁) :
    HasUniformMetricPerturbationRealization (I := I) (M := M) gBase Λ
      (metricPerturbationRealizationParameters (I := I) (M := M) gBase Λ Kb₀ Kb₁) := by
  have hMorreyDim : Module.finrank ℝ E / 2 + 2 = 3 := by
    rw [hDim]
  obtain ⟨hCpt, hmorrey⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyTwoC_spec (I := I) (M := M) gBase (le_trans zero_le_one hΛ) hMorreyDim
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (de_turck_remainder_contraction_threshold_pos (Module.finrank ℝ E)).le
  · exact de_turck_remainder_contraction_threshold_le_third_of_ne_zero (Module.finrank ℝ E)
  · exact de_turck_remainder_contraction_threshold_lt_one_of_ne_zero (Module.finrank ℝ E)
  · exact actionRealizationRadius_pos hCpt
      (curvatureActionRankTwoConstant (Module.finrank ℝ E) Λ Kb₀ Kb₁)
      (Module.finrank ℝ E)
  · intro g hEq hjet T hT
    have hjet1 := hjet 1 (by norm_num)
    have hjet2 := hjet 2 (by norm_num)
    have hjet3 := hjet 3 (by norm_num)
    have hcomp : ∀ (x : M) (v : TangentSpace I x),
        Λ⁻¹ * gBase.inner x v v ≤ g.inner x v v ∧
          g.inner x v v ≤ Λ * gBase.inner x v v :=
      fun x v => hEq.2 x (Set.mem_univ x) v
    have hact := isCurvAction0_rankTwo_of_uniform_metric_bounds (I := I) (M := M) gBase g hΛ
      hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁ hcomp hjet1 hjet2 hjet3
    have hreal := realize_at_action (I := I) (M := M) hDim g hact hCpt
      (hmorrey g hEq hjet1 hjet2)
    simpa only [metricPerturbationRealizationParameters] using hreal T hT

theorem exists_uniform_metric_perturbation_realization_parameters
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ R : MetricPerturbationRealizationParameters,
      HasUniformMetricPerturbationRealization (I := I) (M := M) gBase Λ R := by
  obtain ⟨Kb₀, hKb₀_nonneg, hKb₀⟩ :=
    CurvatureOperator.Bounds.Uniform.exists_uniform_riemannOp_LeviCivita_gNorm_bound (I := I) (M := M) gBase
  obtain ⟨Kb₁, hKb₁_nonneg, hKb₁⟩ :=
    Bounds.exists_curvJet_sup (I := I) (M := M) gBase 1
  have hKb₁' : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁ := by
    intro x
    simpa using hKb₁ x
  exact ⟨metricPerturbationRealizationParameters (I := I) (M := M) gBase Λ Kb₀ Kb₁,
    has_uniform_metric_perturbation_realization (I := I) (M := M) hDim gBase hΛ
      hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁'⟩

theorem horizon_action_pos {Ctop B0 B1 D ρ Cpt K : ℝ} (d : ℕ)
    (hCtop : 0 ≤ Ctop) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hD : 0 ≤ D) (hρ : 0 < ρ)
    (hCpt : 0 ≤ Cpt) :
    0 < lowRegularityTimeHorizon Ctop B0 B1 D ρ (actionRealizationRadius Cpt K d) :=
  lowRegularityTimeHorizon_pos hCtop hB0 hB1 hD hρ (actionRealizationRadius_pos hCpt K d)

theorem lowRegularityTimeHorizon_uniform_pos {Ctop B0 B1 D ρ Cpt : ℝ} {Fc : ℕ → ℝ} (d : ℕ)
    (hCtop : 0 ≤ Ctop) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hD : 0 ≤ D) (hρ : 0 < ρ)
    (hCpt : 0 ≤ Cpt) (hFc : ∀ p, 0 ≤ Fc p) :
    0 < lowRegularityTimeHorizon Ctop B0 B1 D ρ (uniformRealizationRadius Cpt Fc d) :=
  lowRegularityTimeHorizon_pos hCtop hB0 hB1 hD hρ (uniformRealizationRadius_pos hCpt hFc d)

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local instance instCompleteSpace_differentialGeometry : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

open Set _root_.Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds


theorem exists_uniform_metricPerturbationRadius
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ K0 K1 : ℝ}
    (hΛ : 1 ≤ Λ) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1)
    (hRm : ∀ (x : M) (v w u : TangentSpace I x),
      gBase.inner x (riemannOp (leviCivitaConnection (I := I) gBase) x v w u)
          (riemannOp (leviCivitaConnection (I := I) gBase) x v w u) ≤
        K0 * gBase.inner x v v * gBase.inner x w w * gBase.inner x u u)
    (hRm1 : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ K1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ g : SmoothRiemannianMetric I M,
      MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
      (∀ a ≤ 3, MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
      ∀ T : SmoothCcTensor g 0 2,
        ‖Analysis.Sobolev.TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
          gFibreOpBound (I := I) (M := M) g (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) (1 / 3) := by
  let R := DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds.metricPerturbationRealizationParameters
    (I := I) (M := M) gBase Λ K0 K1
  have hR : DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds.HasUniformMetricPerturbationRealization
      (I := I) (M := M) gBase Λ R :=
    DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds.has_uniform_metric_perturbation_realization
      (I := I) (M := M) hDim gBase hΛ hK0 hRm hK1 hRm1
  refine ⟨R.radius, hR.radius_pos, ?_⟩
  intro g hEq hjet T hT
  have hT' : ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1) T‖ ≤
      R.radius := by
    rw [← norm_ccHs_eq_smoothHs]
    have htwo : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [htwo]
    exact hT
  have h := hR.realize g hEq hjet T hT'
  exact metricCauchySchwarzBound_mono (I := I) (M := M) g
    (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) hR.threshold_le_third h

end DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds

end
