module

public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimFibreTypeSequence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimChartApplications
public import DifferentialGeometry.Geometry.Collapse.SlimFibreChart
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Filter Function Metric Bundle WithLp Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.ExactSplitting
open DifferentialGeometry.MetricGeometry

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

universe u

section Consumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [SigmaCompactSpace X]
  [RiemannianBundle (fun x : X => TangentSpace I x)]
  [IsRiemannianManifold I X] [CompleteSpace X]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x)]

theorem SlimZeroLevelChart.zeroLevel_compact_connected {g : SmoothRiemannianMetric I X}
    {hEnorm : IsMetricNorm g} {Δ σ : ℝ} (hΔ : 0 < Δ) {Y : Type*} [MetricSpace Y] {p : X}
    {y₀ : Y} {β : ℝ} {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
    (P : SlimZeroLevelChart g hEnorm Δ σ α) :
    IsCompact {x | x ∈ ball p (10 ^ 6 * Δ) ∧ P.coord x = 0} ∧
      {x | x ∈ ball p (10 ^ 6 * Δ) ∧ P.coord x = 0}.Nonempty ∧
      ConnectedSpace {x // x ∈ ball p (10 ^ 6 * Δ) ∧ P.coord x = 0} ∧
      (Nonempty ({x // x ∈ ball p (10 ^ 6 * Δ) ∧ P.coord x = 0} ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
        Nonempty ({x // x ∈ ball p (10 ^ 6 * Δ) ∧ P.coord x = 0} ≃ₜ
          (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))) := by
  obtain ⟨hcpt, hne, -, -⟩ := SlimChart.isCompact_zeroLevel hΔ P.toSlimChart
  exact ⟨hcpt, hne, P.zeroLevel_connected, P.zeroLevel_type⟩

end Consumer

end DifferentialGeometry.Geometry.Collapse
