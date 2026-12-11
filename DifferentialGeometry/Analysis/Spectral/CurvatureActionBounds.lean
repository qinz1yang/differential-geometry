module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.UniformBochner
public import DifferentialGeometry.Geometry.Curvature.Bounds.UniformFirstJet

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

noncomputable def curvatureActionRankTwoConstant (d : ℕ) (Λ Kb₀ Kb₁ : ℝ) : ℝ :=
  ptCurvZeroC d
    (Λ ^ 2 * (Bounds.riemannDiffC Λ Λ Λ + Real.sqrt Kb₀))
    (Bounds.rmOneOpC Λ Kb₀ Kb₁)

noncomputable def curvatureActionRankThreeConstant (d : ℕ) (Λ Kb₀ Kb₁ : ℝ) : ℝ :=
  ptCurvRankC d 3
    (Λ ^ 2 * (Bounds.riemannDiffC Λ Λ Λ + Real.sqrt Kb₀))
    (Bounds.rmOneOpC Λ Kb₀ Kb₁)

theorem isCurvAction0_rankTwo_of_uniform_metric_bounds
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Kb₀ Kb₁ : ℝ}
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
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    IsCurvAction0 (I := I) (M := M) g₀ 2
      (curvatureActionRankTwoConstant (Module.finrank ℝ E) Λ Kb₀ Kb₁) := by
  have hR0 := Bounds.uniformCurvSup_of (I := I) (M := M) gBase g₀ hΛ
    hKb₀_nonneg hKb₀ hcomp hjet1 hjet2
  have hC1 : 0 ≤ Bounds.rmOneOpC Λ Kb₀ Kb₁ :=
    Bounds.rmOneOpC_nonneg (le_trans zero_le_one hΛ) hKb₁_nonneg
  have hR1 := Bounds.uniformRmOpOne_of (I := I) (M := M) gBase g₀ hΛ
    hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁ hcomp hjet1 hjet2 hjet3
  refine IsCurvAction0.mk
    (ptCurvZeroC_nonneg (Module.finrank ℝ E)
      (Λ ^ 2 * (Bounds.riemannDiffC Λ Λ Λ + Real.sqrt Kb₀))
      (Bounds.rmOneOpC Λ Kb₀ Kb₁)) ?_
  intro S
  have h := ptCurv_zero_of (I := I) (M := M) g₀ hR0 hC1 hR1 S
  simpa only [curvatureActionRankTwoConstant, Finset.sum_range_succ, Finset.sum_range_zero,
    CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_succ, Nat.add_zero, zero_add] using h

theorem isCurvAction0_rankThree_of_uniform_metric_bounds
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Kb₀ Kb₁ : ℝ}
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
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁)
    (hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ)
    (hjet3 : MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g₀ gBase Λ) :
    IsCurvAction0 (I := I) (M := M) g₀ 3
      (curvatureActionRankThreeConstant (Module.finrank ℝ E) Λ Kb₀ Kb₁) := by
  have hR0 := Bounds.uniformCurvSup_of (I := I) (M := M) gBase g₀ hΛ
    hKb₀_nonneg hKb₀ hcomp hjet1 hjet2
  have hC1 : 0 ≤ Bounds.rmOneOpC Λ Kb₀ Kb₁ :=
    Bounds.rmOneOpC_nonneg (le_trans zero_le_one hΛ) hKb₁_nonneg
  have hR1 := Bounds.uniformRmOpOne_of (I := I) (M := M) gBase g₀ hΛ
    hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁ hcomp hjet1 hjet2 hjet3
  refine IsCurvAction0.mk
    (ptCurvRankC_nonneg (Module.finrank ℝ E) 3
      (Λ ^ 2 * (Bounds.riemannDiffC Λ Λ Λ + Real.sqrt Kb₀))
      (Bounds.rmOneOpC Λ Kb₀ Kb₁)) ?_
  intro S
  have h := ptCurv_zero_rank_of (I := I) (M := M) g₀ 3 hR0 hC1 hR1 S
  simpa only [curvatureActionRankThreeConstant, Finset.sum_range_succ, Finset.sum_range_zero,
    CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_succ, Nat.add_zero, zero_add] using h

theorem uniform_curvature_action_bounds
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
    ∀ (g : SmoothRiemannianMetric I M),
      MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
      (∀ a : ℕ, a ≤ 3 →
        MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
      IsCurvAction0 (I := I) (M := M) g 2
          (DifferentialGeometry.Analysis.Spectral.curvatureActionRankTwoConstant
            (Module.finrank ℝ E) Λ Kb₀ Kb₁) ∧
        IsCurvAction0 (I := I) (M := M) g 3
          (DifferentialGeometry.Analysis.Spectral.curvatureActionRankThreeConstant
            (Module.finrank ℝ E) Λ Kb₀ Kb₁) := by
  intro g hEq hjet
  have hcomp : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g.inner x v v ∧
        g.inner x v v ≤ Λ * gBase.inner x v v :=
    fun x v => hEq.2 x (Set.mem_univ x) v
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hjet3 := hjet 3 (by norm_num)
  constructor
  · exact DifferentialGeometry.Analysis.Spectral.isCurvAction0_rankTwo_of_uniform_metric_bounds (I := I) (M := M)
      gBase g hΛ hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁ hcomp hjet1 hjet2 hjet3
  · exact DifferentialGeometry.Analysis.Spectral.isCurvAction0_rankThree_of_uniform_metric_bounds (I := I) (M := M)
      gBase g hΛ hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁ hcomp hjet1 hjet2 hjet3

structure CurvatureActionParameters where
  rankTwo : ℝ
  rankThree : ℝ

noncomputable def curvatureActionParameters (d : ℕ) (Λ Kb₀ Kb₁ : ℝ) : CurvatureActionParameters where
  rankTwo := curvatureActionRankTwoConstant d Λ Kb₀ Kb₁
  rankThree := curvatureActionRankThreeConstant d Λ Kb₀ Kb₁

structure HasUniformCurvatureActionBounds
    (gBase : SmoothRiemannianMetric I M) (Λ : ℝ) (K : CurvatureActionParameters) : Prop where
  bounds : ∀ (g : SmoothRiemannianMetric I M),
    MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
    (∀ a : ℕ, a ≤ 3 →
      MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
    IsCurvAction0 (I := I) (M := M) g 2 K.rankTwo ∧
      IsCurvAction0 (I := I) (M := M) g 3 K.rankThree

theorem has_uniform_curvature_action_bounds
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
    HasUniformCurvatureActionBounds (I := I) (M := M) gBase Λ
      (curvatureActionParameters (Module.finrank ℝ E) Λ Kb₀ Kb₁) := by
  refine ⟨?_⟩
  intro g hEq hjet
  simpa only [curvatureActionParameters] using
    DifferentialGeometry.Analysis.Spectral.uniform_curvature_action_bounds
      (I := I) (M := M) gBase hΛ hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁ g hEq hjet

theorem exists_uniform_curvature_action_parameters
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ K : CurvatureActionParameters, HasUniformCurvatureActionBounds (I := I) (M := M) gBase Λ K := by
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
  exact ⟨curvatureActionParameters (Module.finrank ℝ E) Λ Kb₀ Kb₁,
    has_uniform_curvature_action_bounds (I := I) (M := M) gBase hΛ
      hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁'⟩

end Spectral
end Analysis
end DifferentialGeometry

end
