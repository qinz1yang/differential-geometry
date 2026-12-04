module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Collapse.EdgeSourceCutoff
public import DifferentialGeometry.Geometry.Collapse.LocalExport.EdgeChart
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Collapse.EdgeRowHeight
public import DifferentialGeometry.Topology.Manifold.RegularLevel.RegularSublevelSlice
public import DifferentialGeometry.Topology.Manifold.ProductSourceChart

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold WithLp
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Manifold DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.MetricGeometry

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

section Packet

variable {M : Type*} [mM : MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]

structure EdgeDiskCollarModel (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm g)
    (Δ σ μ b γ β : ℝ) (A : Set M) (ρ F : M → ℝ)
    extends EdgeChart g hEnorm Δ σ μ b γ β A ρ F where
  slabOpen : TopologicalSpace.Opens M
  slabOpen_subset : (slabOpen : Set M) ⊆ ball center (20 * Δ)
  slab_subset : ∀ y ∈ ball center (100 * Δ), |coord y| ≤ 4 * Δ →
    edgeRowHeight Δ F ρ y ≤ 4 * Δ → y ∈ slabOpen
  contMDiff_coord_slab :
    letI := chartedSpaceTransHomeomorph (M := slabOpen) Manifold.euclideanThreeProdHomeomorph
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (fun y : slabOpen => coord y)
  contMDiff_height_slab :
    letI := chartedSpaceTransHomeomorph (M := slabOpen) Manifold.euclideanThreeProdHomeomorph
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (fun y : slabOpen => 4 * Δ - edgeRowHeight Δ F ρ y)
  regular_fibre :
    letI := chartedSpaceTransHomeomorph (M := slabOpen) Manifold.euclideanThreeProdHomeomorph
    ∀ y : slabOpen, coord y = 0 → 0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y →
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (fun y : slabOpen => coord y) y)
  regular_boundary :
    letI := chartedSpaceTransHomeomorph (M := slabOpen) Manifold.euclideanThreeProdHomeomorph
    ∀ y : slabOpen, coord y = 0 → 4 * Δ - edgeRowHeight Δ F ρ y = 0 →
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun y : slabOpen => ((coord y, 4 * Δ - edgeRowHeight Δ F ρ y) : ℝ × ℝ)) y)
  diskModel :
    letI := chartedSpaceTransHomeomorph (M := slabOpen) Manifold.euclideanThreeProdHomeomorph
    letI : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ slabOpen := Manifold.edgeSource_isManifold
    letI := regularSublevelChartedSpace finrank_real_prod_euclideanTwo contMDiff_coord_slab
      contMDiff_height_slab regular_fibre regular_boundary
    ClosedCell 2 ≃ₘ⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
      {y : slabOpen // coord y = 0 ∧ 0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y}
  boundary_level :
    letI := chartedSpaceTransHomeomorph (M := slabOpen) Manifold.euclideanThreeProdHomeomorph
    letI : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ slabOpen := Manifold.edgeSource_isManifold
    letI := regularSublevelChartedSpace finrank_real_prod_euclideanTwo contMDiff_coord_slab
      contMDiff_height_slab regular_fibre regular_boundary
    (∀ y : {y : slabOpen // coord y = 0 ∧ 0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y},
      (𝓡∂ (1 + 1)).IsBoundaryPoint y → edgeRowHeight Δ F ρ y = 4 * Δ) ∧
    ∀ y : {y : slabOpen // coord y = 0 ∧ 0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y},
      edgeRowHeight Δ F ρ y = 4 * Δ → (𝓡∂ (1 + 1)).IsBoundaryPoint y
  trivial :
    letI := chartedSpaceTransHomeomorph (M := slabOpen) Manifold.euclideanThreeProdHomeomorph
    letI : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ slabOpen := Manifold.edgeSource_isManifold
    letI := regularSublevelChartedSpace finrank_real_prod_euclideanTwo contMDiff_coord_slab
      contMDiff_height_slab regular_fibre regular_boundary
    ∀ (a₀ b₀ : ℝ), -(4 * Δ) < a₀ → ∀ (h0 : (0 : ℝ) ∈ Ioo a₀ b₀), b₀ < 4 * Δ →
    let Q₀ : TopologicalSpace.Opens ℝ := ⟨Ioo a₀ b₀, isOpen_Ioo⟩
      ∃ Θ' : {y : slabOpen // coord y = 0 ∧ 0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y} × Q₀ → slabOpen,
        ContMDiff ((𝓡∂ (1 + 1)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ Θ' ∧
        (∀ p, coord (Θ' p) = p.2 ∧ 0 ≤ 4 * Δ - edgeRowHeight Δ F ρ (Θ' p)) ∧
        (∀ x, Θ' (x, ⟨0, h0⟩) = x) ∧ Injective Θ' ∧
        (∃ r' : ℝ, 0 < r' ∧ (∀ p, 4 * Δ - edgeRowHeight Δ F ρ p.1 < r' → edgeRowHeight Δ F ρ (Θ' p) = edgeRowHeight Δ F ρ p.1) ∧
          ∃ (U : Set slabOpen) (hU : IsOpen U),
          ∃ D : ℝ → (⟨U, hU⟩ : TopologicalSpace.Opens slabOpen) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
              (⟨U, hU⟩ : TopologicalSpace.Opens slabOpen),
            ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
              (fun q : ℝ × (⟨U, hU⟩ : TopologicalSpace.Opens slabOpen) => D q.1 q.2) ∧
            D 0 = Diffeomorph.refl _ _ ∞ ∧ (∀ s t, (D s).trans (D t) = D (s + t)) ∧
            (∀ p, ∃ hp : (p.1 : slabOpen) ∈ U, Θ' p = (D (p.2 : ℝ) ⟨p.1, hp⟩ : slabOpen)) ∧
            (∀ z : (⟨U, hU⟩ : TopologicalSpace.Opens slabOpen), coord (z : slabOpen) = 0 →
              -r' ≤ 4 * Δ - edgeRowHeight Δ F ρ (z : slabOpen) → ∀ t ∈ Ioo a₀ b₀, coord (D t z : slabOpen) = t) ∧
            ∀ (z : (⟨U, hU⟩ : TopologicalSpace.Opens slabOpen)) (t : ℝ), |4 * Δ - edgeRowHeight Δ F ρ (z : slabOpen)| < r' →
              edgeRowHeight Δ F ρ (D t z : slabOpen) = edgeRowHeight Δ F ρ (z : slabOpen)) ∧
        ∃ O' : Set slabOpen, IsOpen O' ∧
          (∀ y : slabOpen, coord y ∈ Ioo a₀ b₀ → 0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y → y ∈ O') ∧
          ∃ R : slabOpen → slabOpen, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ R O' ∧
            ∀ (y : slabOpen) (hy : coord y ∈ Ioo a₀ b₀),
              0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y →
              ∃ hR : coord (R y) = 0 ∧ 0 ≤ 4 * Δ - edgeRowHeight Δ F ρ (R y),
                Θ' (⟨R y, hR⟩, ⟨coord y, hy⟩) = y
  tsupport_cutoff_subset : tsupport ((Subtype.val : ball center (100 * Δ) → M).extend
    (fun x => edgeCoordinateProfile (coord x.val / Δ) *
      edgeHeightProfile (F x.val / (Δ * ρ x.val))) 0) ⊆ closedBall center (129 / 10 * Δ)

end Packet

end DifferentialGeometry.Geometry.Collapse
