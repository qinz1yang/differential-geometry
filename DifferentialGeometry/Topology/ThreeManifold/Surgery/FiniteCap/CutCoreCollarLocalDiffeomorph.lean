module

public import DifferentialGeometry.Topology.Manifold.LiftedChartLocalDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreSmoothManifold
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreBoundaryAtlas
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankFacts

@[expose] public section

set_option autoImplicit false
noncomputable section
open IsManifold
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Surgery
private abbrev LocalCollarE3 := EuclideanSpace ℝ (Fin 3)
abbrev LocalCollarE2 := EuclideanSpace ℝ (Fin 2)
private abbrev LocalCollarS2 := Metric.sphere (0 : LocalCollarE3) 1
abbrev LocalCollarBoundaryModel := (𝓡 2).prod (𝓡∂ 1)
abbrev LocalCollarModel := (𝓡 2).prod 𝓘(ℝ)
abbrev LocalCollarHalfSpace := ModelProd LocalCollarE2 (EuclideanHalfSpace 1)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hdim : Module.finrank ℝ E = 3) (hδ : ∀ i, 0 < precision i)
variable (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph LocalCollarModel I ∞ (f i))

include hs in
theorem cuttingCollarMap_isLocalDiffeomorph (b : ι × Bool) :
    let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
      halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
    let : ChartedSpace LocalCollarHalfSpace (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
    IsLocalDiffeomorph LocalCollarBoundaryModel LocalCollarBoundaryModel ∞
      (cuttingCollarMap hδ f (fun i => (hf i).injective) hdisj b) := by
  let : ChartedSpace (EuclideanHalfSpace 1) (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedIntervalChartedSpace (cuttingCollarWidth_pos (hδ b.1))
  let : IsManifold (𝓡∂ 1) ∞ (Ico (0 : ℝ) (cuttingCollarWidth (precision b.1))) :=
    halfClosedInterval_isManifold (cuttingCollarWidth_pos (hδ b.1))
  let : ChartedSpace LocalCollarHalfSpace (cutCore f) := cutCoreBoundaryChartedSpace I hdim hδ f hf hdisj
  let : IsManifold LocalCollarBoundaryModel ∞ (cutCore f) := cutCore_isManifold I hdim hδ f hf hdisj hs
  apply isLocalDiffeomorph_of_lifted_charts LocalCollarBoundaryModel _ (isOpenEmbedding_cuttingCollarMap hδ f hf hdisj b)
  intro q
  apply subset_maximalAtlas
  exact Or.inr ⟨⟨b, q⟩, rfl⟩
end DifferentialGeometry.Topology.ThreeManifold.Surgery
