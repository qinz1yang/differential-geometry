module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeCollarSingularMargin
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

theorem collar_mem_band {Δ η t : ℝ} (hΔ : 0 < Δ) (hη : |η| < 5 * Δ)
    (ht1 : 39 / 10 * Δ < t) (ht2 : t < 41 / 10 * Δ) :
    |η| ≤ 10 * Δ ∧ Δ / 10 ≤ t ∧ t ≤ 10 * Δ :=
  ⟨by linarith, by linarith, by linarith⟩

theorem band_mem_band {Δ η t h : ℝ} (hΔ : 1 ≤ Δ) (hh : h ≤ 1 / 1000)
    (hη : |η| < 401 / 100 * Δ) (ht : |t - 4 * Δ| < h) :
    |η| ≤ 10 * Δ ∧ Δ / 10 ≤ t ∧ t ≤ 10 * Δ := by
  have h1 := (abs_lt.mp ht).1
  have h2 := (abs_lt.mp ht).2
  exact ⟨by linarith, by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [mM : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem EdgeChart.collar_ratio {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {Δ σ μ b γ β : ℝ} {A : Set M} {ρ F : M → ℝ} (c : EdgeChart g hEnorm Δ σ μ b γ β A ρ F)
    {x : M} (hx : x ∈ ball c.center (100 * Δ)) (hη : |c.coord x| ≤ 10 * Δ)
    (hF1 : Δ / 10 ≤ F x / ρ x) (hF2 : F x / ρ x ≤ 10 * Δ) :
    99 / 100 ≤ ρ x ∧ ρ x ≤ 101 / 100 := by
  obtain ⟨hq, -⟩ := c.collar x hx hη hF1 hF2
  exact hq

theorem EdgeChart.collar_conorm_anchor {g : SmoothRiemannianMetric I M}
    {hEnorm : IsMetricNorm g} {Δ σ μ b γ β : ℝ} {A : Set M} {ρ F : M → ℝ}
    (c : EdgeChart g hEnorm Δ σ μ b γ β A ρ F) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 100)
    (hβ1 : β ≤ 1 / 100000) {x : M} (hx : x ∈ ball c.center (100 * Δ)) (hη : |c.coord x| ≤ 10 * Δ)
    (hF1 : Δ / 10 ≤ F x / ρ x) (hF2 : F x / ρ x ≤ 10 * Δ) {y : M} (hy : y ∈ ball x (100 * ρ x))
    (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ‖ξ‖ = 1) :
    ∃ W : TangentSpace I y, g.inner y W W = 1 ∧
      (1 - (γ + β)) / ρ x < inner ℝ (mvfderiv (I := I)
        (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ ∧
      9 / 10 < inner ℝ (mvfderiv (I := I)
        (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ := by
  have hq := c.collar_ratio hx hη hF1 hF2
  obtain ⟨W, hW, hlow, -⟩ := c.collar_singular_margin hγ hγ1 hβ1 hx hη hF1 hF2 hy ξ hξ
  have hρx : 0 < ρ x := by linarith [hq.1]
  have hsc : inner ℝ (ρ x • mvfderiv (I := I)
      (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ =
      ρ x * inner ℝ (mvfderiv (I := I)
        (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ :=
    real_inner_smul_left _ ξ (ρ x)
  rw [hsc] at hlow
  have h1 : (1 - (γ + β)) / ρ x < inner ℝ (mvfderiv (I := I)
      (Comparison.Toponogov.edgeReferenceCoordinates ![c.coord, fun z => F z / ρ z]) y W) ξ := by
    rw [div_lt_iff₀ hρx]
    linarith
  have h2 : 9 / 10 ≤ (1 - (γ + β)) / ρ x := by
    rw [le_div_iff₀ hρx]
    linarith [hq.2]
  exact ⟨W, hW, h1, by linarith⟩

end DifferentialGeometry.Geometry.Collapse
