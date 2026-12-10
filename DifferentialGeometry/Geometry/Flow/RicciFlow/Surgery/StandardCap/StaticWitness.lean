module

public import DifferentialGeometry.Geometry.Boundary.Model.NonemptyBoundaryH
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticThresholds
public import DifferentialGeometry.Geometry.Metric.CurveVariation.Basic
public import DifferentialGeometry.Geometry.Neck.InsertionOrientation
public import DifferentialGeometry.Topology.Manifold.Attachment.RadialWitness
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Topology.Manifold.ProductHalfSpaceBoundary
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs

@[expose] public section


set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold IsManifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Boundary.Manifold
open DifferentialGeometry.Topology.Manifold.Attachment DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.instChartedSpaceEuclideanHalfSpaceOfNatNatCap : ChartedSpace (EuclideanHalfSpace 3) StaticWitness.Cap := closedBallChartedSpace transitionEnd_pos
local instance instIsManifoldStaticWitness : IsManifold (𝓡∂ 3) ∞ StaticWitness.Cap := closedBall_isManifold transitionEnd_pos
local instance instChartedSpaceStaticWitness : ChartedSpace StaticWitness.E2 (BoundaryManifold (𝓡∂ 3) StaticWitness.Cap) :=
  BoundaryManifold.chartedSpace (I := 𝓡∂ 3)
private local instance : IsManifold (𝓡 2) ∞ (BoundaryManifold (𝓡∂ 3) StaticWitness.Cap) :=
  BoundaryManifold.isManifold (I := 𝓡∂ 3)
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace StaticWitness.E3 (InsertionQuotient hB) := radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (InsertionQuotient hB) := radialCapAttachment_isManifold transitionEnd_pos hB

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

private local instance imageRegularSpace (d : normalizedDatum g x₀ δ k) : RegularSpace d.controlledImage :=
  d.controlledChart.symm.toHomeomorph.isEmbedding.isInducing.regularSpace

theorem exists_canonicalStaticInsertionWitness :
    ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 4)),
          Nonempty (CanonicalStaticInsertionWitness d A hA D m ε) := by
  obtain ⟨_, _, A, hA, hsmall, hmod⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticThresholds.exists_uniform_positiveCoordinate_static_estimates
  refine ⟨A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, hhalf, hb⟩ := hmod D hD m ε hε
  refine ⟨δ₀, hδ₀, hhalf, ?_⟩
  intro δ hδ hle
  obtain ⟨hAB, hfit, htip, hbound⟩ := hb δ hδ hle
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  exact ⟨canonicalStaticInsertionWitness d A hA D hD m ε hAB hfit htip
    (hbound g x₀ d.oriented).1⟩
end DifferentialGeometry.RicciFlow.Surgery.StandardCap
