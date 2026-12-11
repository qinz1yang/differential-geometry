module

public import DifferentialGeometry.Geometry.Boundary.InteriorCompletion
public import DifferentialGeometry.Geometry.Collapse.Boundary.Scale
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelChartFamily

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Boundary.connectedSpace_pieceInterior_top

structure BoundaryCompletion (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) where
  metric : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)
  agree : Set (W.pieceInterior ⊤)
  isOpen_agree : IsOpen agree
  far_subset_agree :
    {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 ≤ distanceToBoundary W g x} ⊆ agree
  inner_eq_on_agree : ∀ x ∈ agree, metric.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x
  inner_le : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace 𝓘(ℝ, E3) x),
    (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v v ≤ metric.inner x v v
  complete : @CompleteSpace (W.pieceInterior ⊤) (inducedMetricSpace metric).toUniformSpace

abbrev BoundaryCharts (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (M : BoundaryCompletion W g) (w Λ : ℝ) (Bscale : BoundaryScale W g w Λ)
    (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
    (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3) : Type 1 :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) M.metric
    (inducedMetricSpace_hmetric M.metric) (fun x => Bscale.rho x) (fun x => Bscale.rho_pos x) Λ β Δ σs K
    σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
    {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
    {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
    {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM

end DifferentialGeometry.Geometry.Collapse
