module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.ScalarHeat.MildSolution
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.MildSolutionGrowth

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff BigOperators NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear
namespace EnergyEstimates

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Hs
open DifferentialGeometry.Analysis.Laplacian.Spectral
open DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem mild_solution_norm_le
    {g : SmoothRiemannianMetric I M} {σ : ℝ} (u₀ : ScalarHs (I := I) (M := M) g σ)
    {N : ScalarHs (I := I) (M := M) g σ → ScalarHs (I := I) (M := M) g σ}
    {L : NNReal} (hN : LipschitzWith L N)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → ScalarHs (I := I) (M := M) g σ}
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      u t = heatSemigroupHsExt (I := I) (M := M) g σ t u₀ +
        ∫ τ in (0 : ℝ)..t,
          heatSemigroupHsExt (I := I) (M := M) g σ (t - τ) (N (u τ))) :
    ∀ t ∈ Set.Icc (0:ℝ) T,
      ‖u t‖ ≤ (‖u₀‖ + ‖N 0‖ * t) * Real.exp ((L : ℝ) * t) := by
  refine DifferentialGeometry.Analysis.Parabolic.QuasiLinear.mild_solution_norm_le
    (S := scalarHsBoundedC0Semigroup (I := I) (M := M) g σ)
    (u₀ := u₀) (N := N) (L := L) hN hT (u := u) hu_cont ?_
  intro t ht
  simpa only [scalarHsBoundedC0Semigroup_apply] using hu_eq t ht

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_quasilinear_local_existence_with_norm_bound
    (g : SmoothRiemannianMetric I M) (σ : ℝ)
    (u₀ : ScalarHs (I := I) (M := M) g σ)
    {N : ScalarHs (I := I) (M := M) g σ → ScalarHs (I := I) (M := M) g σ}
    {L : ℝ≥0} (hN : LipschitzWith L N) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → ScalarHs (I := I) (M := M) g σ,
      ContinuousOn u (Set.Icc 0 T) ∧
      u 0 = u₀ ∧
      (∀ t ∈ Set.Icc (0:ℝ) T,
        u t = heatSemigroupHsExt (I := I) (M := M) g σ t u₀ +
          ∫ τ in (0:ℝ)..t,
            heatSemigroupHsExt (I := I) (M := M) g σ (t - τ) (N (u τ))) ∧
      (∀ t ∈ Set.Icc (0:ℝ) T,
        ‖u t‖ ≤ (‖u₀‖ + ‖N 0‖ * t) * Real.exp ((L : ℝ) * t)) := by
  obtain ⟨T, hT_pos, u, hu_cont, hu_zero, hu_eq⟩ :=
    scalar_quasilinear_local_existence (I := I) (M := M) g σ u₀ hN
  refine ⟨T, hT_pos, u, hu_cont, hu_zero, hu_eq, ?_⟩
  exact mild_solution_norm_le (I := I) (M := M) (g := g) (σ := σ) u₀ hN
    hT_pos.le hu_cont hu_eq

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem scalar_quasilinear_local_existence_with_norm_bound_Hk
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (u₀ : HkScalar (I := I) (M := M) g k)
    {N : HkScalar (I := I) (M := M) g k → HkScalar (I := I) (M := M) g k}
    {L : ℝ≥0} (hN : LipschitzWith L N) :
    ∃ T : ℝ, 0 < T ∧ ∃ u : ℝ → HkScalar (I := I) (M := M) g k,
      ContinuousOn u (Set.Icc 0 T) ∧
      u 0 = u₀ ∧
      (∀ t ∈ Set.Icc (0:ℝ) T,
        u t = heatSemigroupHsExt (I := I) (M := M) g (k : ℝ) t u₀ +
          ∫ τ in (0:ℝ)..t,
            heatSemigroupHsExt (I := I) (M := M) g (k : ℝ) (t - τ) (N (u τ))) ∧
      (∀ t ∈ Set.Icc (0:ℝ) T,
        ‖u t‖ ≤ (‖u₀‖ + ‖N 0‖ * t) * Real.exp ((L : ℝ) * t)) :=
  scalar_quasilinear_local_existence_with_norm_bound (I := I) (M := M) g
    (k : ℝ) u₀ hN

end EnergyEstimates
end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
