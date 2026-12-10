module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Collapse.EdgeModelFibreDisk
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface.EdgeCoreGlobalSmoothing

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Function Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface

open DifferentialGeometry.Topology DifferentialGeometry.Manifold.RegularLevel

local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

variable {Z : Type*} [MetricSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) Z]
  [CompleteSpace Z] [ConnectedSpace Z]

theorem finiteSurface_edge_model_global_profile (o : ManifoldOrientation (𝓡 2) Z 2) {r : ℕ∞}
    (k : ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2 (TangentSpace (𝓡 2) : Z → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : Z) (w : TangentSpace (𝓡 2) x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (k.inner x w w)))
    (hK : ∀ x (v w : TangentSpace (𝓡 2) x), 0 ≤ k.sectionalCurvature x v w)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 100) :
    ∃ δ₀ > 0, ∀ (z₀ : Z) (q : Z → ℝ) (δ : ℝ), 0 < δ → δ ≤ δ₀ → q z₀ = 0 →
      (∀ y ∈ closedBall z₀ 10, 0 ≤ q y) →
      (∀ y ∈ closedBall z₀ 10, ∀ y' ∈ closedBall z₀ 10, |dist (q y) (q y') - dist y y'| ≤ δ) →
      (∀ t ∈ Icc (0 : ℝ) 10, ∃ y ∈ closedBall z₀ 10, |q y - t| ≤ δ) →
      ∀ μ : ℝ, 0 < μ → μ < 1 / 100 →
      ∃ F : Z → ℝ, ∀ Δ : ℝ, 0 < Δ →
        (∀ x, |Δ * F x - Δ * dist x z₀| < μ * Δ) ∧
        (∀ x, Δ * Analysis.edgeModelCore F x =
          Δ * DifferentialGeometry.Analysis.edgeSublevelProfile (Δ * F x / Δ)) ∧
        Nonempty (ClosedCell 2 ≃ₜ {x : Collapse.edgeModelCylinder z₀ Δ //
          (((x : ℝ × Z).1, Δ * Analysis.edgeModelCore F (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 ∧
          0 ≤ 4 * Δ - (((x : ℝ × Z).1, Δ * Analysis.edgeModelCore F (x : ℝ × Z).2) : ℝ × ℝ).2}) := by
  obtain ⟨δ₀, hδ₀, hrow⟩ := finiteSurface_edge_model_core_global o k hr hnorm hK hε hε1
  refine ⟨δ₀, hδ₀, fun z₀ q δ hδ hδ0 hq0 hqnn hdist hdense μ hμ hμ1 => ?_⟩
  obtain ⟨F, -, hFr, -, h, hEq, ⟨W, hW, hW9, hh⟩, -, -, -, hdisks, -, h4, -⟩ :=
    hrow z₀ q δ hδ hδ0 hq0 hqnn hdist hdense μ hμ hμ1
  obtain ⟨-, -, -, b, hb, hrange, -⟩ := hdisks 4 ⟨by norm_num, by norm_num⟩
  refine ⟨F, fun Δ hΔ => ⟨fun x => ?_, fun x => ?_, ?_⟩⟩
  · rw [← mul_sub, abs_mul, abs_of_pos hΔ, mul_comm]
    exact mul_lt_mul_of_pos_right (hFr x) hΔ
  · rw [mul_div_cancel_left₀ _ hΔ.ne']
    rfl
  · rw [← hEq]
    let _ := regularSublevelChartedSpace DifferentialGeometry.Analysis.finrank_real_prod_euclideanTwo
      (Collapse.edgeModelCylinder_contMDiff_time (𝓡 2) z₀ Δ h)
      (Collapse.edgeModelCylinder_contMDiff_height hW hW9 hh Δ (4 * Δ))
      (Collapse.edgeModelCylinder_regular (𝓡 2) z₀ Δ (4 * Δ) h)
      (Collapse.edgeModelCylinder_regular_boundary hW hW9 hh h4 hΔ)
    obtain ⟨φ⟩ := (Collapse.edgeModelCylinder_fibre_closedCell DifferentialGeometry.Analysis.finrank_real_prod_euclideanTwo
      hW hW9 hh h4 hb hrange hΔ).1
    exact ⟨φ.toHomeomorph⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface
