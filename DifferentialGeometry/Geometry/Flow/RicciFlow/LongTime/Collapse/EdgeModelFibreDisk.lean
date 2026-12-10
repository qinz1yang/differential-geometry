module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Collapse.EdgeModelFibreDisk
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteSurface.EdgeCoreBinding

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

open DifferentialGeometry.Manifold.RegularLevel DifferentialGeometry.Topology

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {d : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (d + 1)) P]

end Kernel

section Cylinder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}

variable {Z : Type*} [MetricSpace Z] [ChartedSpace H' Z]

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

end Cylinder

section DiskBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {Z : Type} [MetricSpace Z] [ChartedSpace H' Z] [IsManifold J ∞ Z] [LocallyCompactSpace Z]
  [SecondCountableTopology Z]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (ModelProd ℝ H') Y]
  [IsManifold (𝓘(ℝ, ℝ).prod J) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

end DiskBundle

section LFR24

open _root_.Bundle
open scoped ENNReal

local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

variable {Z : Type*} [MetricSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) Z]
  [CompleteSpace Z] [ConnectedSpace Z]

theorem finiteSurface_edge_model_fibre_closedCell (o : ManifoldOrientation (𝓡 2) Z 2) {r : ℕ∞}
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
      ∃ (h : Z → ℝ) (W : Set Z) (hW : IsOpen W) (hW9 : closedBall z₀ 9 ⊆ W)
        (hh : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ h W)
        (h4 : ∀ x, dist x z₀ < 9 → h x = 4 → mvfderiv (𝓡 2) h x ≠ 0),
        (∀ x, 21 / 10 ≤ dist x z₀ → dist x z₀ ≤ 9 → |h x - dist x z₀| < μ ∧
          ∀ v ∈ k.finiteMinimizingDirectionsTo ({z₀} : Set Z) x, ∀ w : TangentSpace (𝓡 2) x,
            |mvfderiv (𝓡 2) h x w + k.inner x v w| ≤ ε / 25 * Real.sqrt (k.inner x w w)) ∧
        ∀ (Δ : ℝ) (hΔ : 0 < Δ),
          letI := regularSublevelChartedSpace DifferentialGeometry.Analysis.finrank_real_prod_euclideanTwo
            (Collapse.edgeModelCylinder_contMDiff_time (𝓡 2) z₀ Δ h)
            (Collapse.edgeModelCylinder_contMDiff_height hW hW9 hh Δ (4 * Δ))
            (Collapse.edgeModelCylinder_regular (𝓡 2) z₀ Δ (4 * Δ) h)
            (Collapse.edgeModelCylinder_regular_boundary hW hW9 hh h4 hΔ)
          Nonempty (ClosedCell 2 ≃ₘ⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ {x : Collapse.edgeModelCylinder z₀ Δ //
              (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 ∧
              0 ≤ 4 * Δ - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2}) ∧
          CompactSpace {x : Collapse.edgeModelCylinder z₀ Δ //
              (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 ∧
              0 ≤ 4 * Δ - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2} ∧
          ConnectedSpace {x : Collapse.edgeModelCylinder z₀ Δ //
              (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 ∧
              0 ≤ 4 * Δ - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2} ∧
          ∀ y : {x : Collapse.edgeModelCylinder z₀ Δ //
              (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 ∧
              0 ≤ 4 * Δ - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2},
            (𝓡∂ (1 + 1)).IsBoundaryPoint y ↔
              h ((y : Collapse.edgeModelCylinder z₀ Δ) : ℝ × Z).2 = 4 := by
  obtain ⟨δ₀, hδ₀, hrow⟩ := FiniteSurface.finiteSurface_edge_model_core o k hr hnorm hK hε hε1
  refine ⟨δ₀, hδ₀, fun z₀ q δ hδ hδ0 hq0 hqnn hdist hdense μ hμ hμ1 => ?_⟩
  obtain ⟨h, ⟨W, hW, hW9, hh⟩, -, -, hcollar, hdisks, -, h4, -⟩ :=
    hrow z₀ q δ hδ hδ0 hq0 hqnn hdist hdense μ hμ hμ1
  obtain ⟨-, -, -, b, hb, hrange, -⟩ := hdisks 4 ⟨by norm_num, by norm_num⟩
  exact ⟨h, W, hW, hW9, hh, h4, hcollar, fun Δ hΔ =>
    Collapse.edgeModelCylinder_fibre_closedCell DifferentialGeometry.Analysis.finrank_real_prod_euclideanTwo hW hW9 hh h4 hb hrange hΔ⟩

end LFR24

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
