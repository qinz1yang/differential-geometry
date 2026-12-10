module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature.GradientSlotBounds
public import DifferentialGeometry.Geometry.Curvature.Bounds.UniformFirstJet

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private noncomputable def gradSlotGridC (C₀ C₁ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then (3 : ℝ) ^ 6 * (2 * C₀) ^ 2
  else (3 : ℝ) ^ 7 * (2 * C₁) ^ 2

theorem exists_uniform_gradSlotCurvCoeff_iteratedCovGrad_fiberNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℕ → ℝ, (∀ i : ℕ, 0 ≤ C i) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 (4 + i) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 2 4 i
                (DifferentialGeometry.Geometry.Operator.Curvature.gradSlotCurvCoeff (I := I) (M := M) g)).toSection x) ≤
            C i := by
  classical
  obtain ⟨Kb₀, hKb₀_nonneg, hKb₀⟩ :=
    CurvatureOperator.Bounds.Uniform.exists_uniform_riemannOp_LeviCivita_gNorm_bound
      (I := I) (M := M) gBase
  obtain ⟨Kb₁, hKb₁_nonneg, hKb₁⟩ :=
    Bounds.exists_curvJet_sup (I := I) (M := M) gBase 1
  have hKb₁' : ∀ x : M,
      Real.sqrt (normSq0S (I := I) gBase x 5
        (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) gBase 4
          (metricRm04 (I := I) (M := M) gBase) 1 x)) ≤ Kb₁ := by
    intro x
    simpa using hKb₁ x
  let C₀ : ℝ :=
    Λ ^ 2 * (Bounds.riemannDiffC Λ Λ Λ + Real.sqrt Kb₀)
  let C₁ : ℝ := Bounds.rmOneOpC Λ Kb₀ Kb₁
  let C : ℕ → ℝ := gradSlotGridC C₀ C₁
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀, Bounds.riemannDiffC]
    positivity
  have hC₁ : 0 ≤ C₁ := by
    dsimp only [C₁]
    exact Bounds.rmOneOpC_nonneg (le_trans zero_le_one hΛ) hKb₁_nonneg
  refine ⟨C, ?_, ?_⟩
  · intro i
    dsimp only [C, gradSlotGridC]
    split <;> positivity
  · intro g hEq hjet i hi x
    have hcomp : ∀ (y : M) (v : TangentSpace I y),
        Λ⁻¹ * gBase.inner y v v ≤ g.inner y v v ∧
          g.inner y v v ≤ Λ * gBase.inner y v v :=
      fun y v ↦ hEq.2 y (Set.mem_univ y) v
    have hjet₁ := hjet 1 (by norm_num)
    have hjet₂ := hjet 2 (by norm_num)
    have hjet₃ := hjet 3 (by norm_num)
    interval_cases i
    · have hR₀ := Bounds.uniformCurvSup_of (I := I) (M := M)
        gBase g hΛ hKb₀_nonneg hKb₀ hcomp hjet₁ hjet₂
      have hz := gradSlot_riemannianFiberNormSq_zero (I := I) (M := M) g hC₀ hR₀ x
      rw [hDim] at hz
      with_unfolding_all
        exact hz
    · have hR₁ := Bounds.uniformRmOpOne_of (I := I) (M := M)
        gBase g hΛ hKb₀_nonneg hKb₀ hKb₁_nonneg hKb₁'
          hcomp hjet₁ hjet₂ hjet₃
      have ho := gradSlot_riemannianFiberNormSq_one (I := I) (M := M) g hC₁ hR₁ x
      rw [hDim] at ho
      with_unfolding_all
        exact ho

end DifferentialGeometry.Analysis.Spectral

end
