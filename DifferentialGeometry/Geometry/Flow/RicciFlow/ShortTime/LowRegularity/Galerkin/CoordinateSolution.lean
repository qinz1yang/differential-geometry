module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.TameSolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Bounds.Class

public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Galerkin

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Geometry.Metric.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

open scoped Classical in
theorem exists_galerkin_coordinate_solution (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 ρ P : ℝ} (hδ : δ < 1) (hCtop : 0 ≤ Ctop) (hB0 : 0 ≤ B0)
    (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
        gFibreOpBound (I := I) (M := M) g₀
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ S) δ)
    (htame : ∀ u v : lowerState (I := I) (M := M) g₀ 1
        (LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P),
      ‖LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal u -
          LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal v‖ ≤
        Ctop * LowRegularity.Uniform.Bounds.lowRegularityOuterRadius Ctop ρ P *
            ‖(u.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2
              (((1 : ℕ) : ℝ) + 2)) - v.1‖ +
          B0 *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
              ((u.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - v.1)‖ +
          B1 *
              (‖(u.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2))‖ +
                ‖(v.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2
                  (((1 : ℕ) : ℝ) + 2))‖) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
              ((u.1 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2
                (((1 : ℕ) : ℝ) + 2)) - v.1)‖)
    {T : ℝ} (hT : 0 < T) :
    ∃ U : ℕ → ℝ → TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ,
      (∀ N, ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        ContinuousOn (fun t => U N t i) (Set.Icc (0 : ℝ) T)) ∧
      (∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
        ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        HasDerivWithinAt (fun r => U N r i)
          (-(TensorEigenIdx.lambda (I := I) (M := M) i) * U N t i +
            Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1
              (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
              (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i)
          (Set.Ici t) t) ∧
      (∀ N, ∀ i, U N 0 i = 0) ∧
      (∀ N, ∀ t, ∀ i, i ∉ eigenIdxFinset (I := I) (M := M) g₀ N →
        U N t i = 0) := by
  classical
  have hRpos : 0 < LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P :=
    LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP
  have hQnn : 0 ≤ LowRegularity.Uniform.Bounds.lowRegularityOuterRadius Ctop ρ P :=
    (LowRegularity.Uniform.Bounds.lowRegularityOuterRadius_pos hCtop hρ hP).le
  have hstep : ∀ N : ℕ,
      ∃ V : ℝ → TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ,
        (∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          ContinuousOn (fun t => V t i) (Set.Icc (0 : ℝ) T)) ∧
        (∀ t ∈ Set.Ico (0 : ℝ) T,
          ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          HasDerivWithinAt (fun r => V r i)
            (-(TensorEigenIdx.lambda (I := I) (M := M) i) * V t i +
              Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
                (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal)
                (eigenIdxFinset (I := I) (M := M) g₀ N) (V t) i)
            (Set.Ici t) t) ∧
        (∀ i, V 0 i = 0) ∧
        (∀ t, ∀ i, i ∉ eigenIdxFinset (I := I) (M := M) g₀ N → V t i = 0) := by
    intro N
    have hκ0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have hκ : ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        1 + TensorEigenIdx.lambda (I := I) (M := M) i ≤ (N : ℝ) + 1 := by
      intro i hi
      rw [mem_eigenIdxFinset] at hi
      linarith
    exact Intrinsic.HeatSemigroup.Galerkin.galerkinTameSolutionOne (I := I) (M := M) g₀ 1 hRpos.le
      (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hδ hCtop hB1 hρ hP hreal)
      hCtop hB0 hB1 hQnn htame
      (eigenIdxFinset (I := I) (M := M) g₀ N) hκ0 hκ hT
  choose U hUcont hUderiv hUinit hUsupp using hstep
  exact ⟨U, hUcont, hUderiv, hUinit, hUsupp⟩

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Galerkin

end
