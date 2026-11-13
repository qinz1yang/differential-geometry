module

public import DifferentialGeometry.Geometry.Collapse.Boundary.Charts
public import DifferentialGeometry.Geometry.Collapse.Boundary.Cusp
public import DifferentialGeometry.Geometry.Collapse.Boundary.Dichotomy
public import DifferentialGeometry.Geometry.Collapse.Boundary.HeightAlignment
public import DifferentialGeometry.Geometry.Collapse.Boundary.Transport
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupply

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ}
  {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

abbrev toBoundaryCompletion : BoundaryCompletion W g :=
  { metric := S.completion.metric
    agree := S.completion.agree
    isOpen_agree := S.completion.isOpen_agree
    far_subset_agree := S.completion.far_subset_agree
    inner_eq_on_agree := S.completion.inner_eq_on_agree
    inner_le := S.completion.inner_le
    complete := S.completion.complete }

abbrev toBoundaryScale : BoundaryScale W g w Λ :=
  { rho := S.rho
    rho_pos := S.rho_pos
    smooth := S.scale_spec.1
    lipschitz := S.scale_spec.2.1
    volume_sandwich := S.scale_spec.2.2.1 }

abbrev toChartFamily :
    BoundaryCharts W g S.toBoundaryCompletion w Λ S.toBoundaryScale β Δ σs K σc μ b s b' s' ε γc βc
      Lmax τ γ δ εr e T V vs ζ Λz oM :=
  S.family

theorem scaleCuspBound :
    boundaryScaleCuspBound β S.boundaryCollar.toBoundaryCollar S.rho :=
  S.scale_spec.2.2.2.1

theorem scaleIndexLower :
    boundaryScaleIndexLower g S.rho n :=
  S.scale_spec.2.2.2.2

theorem cuspSmall :
    boundaryCuspSmall βd δn w Λ S.boundaryCollar.toBoundaryCollar S.rho :=
  ⟨S.cusp_spec.1, S.cusp_spec.2.1⟩

theorem cuspKleinerLott :
    boundaryCuspKleinerLott βd δn w Λ S.boundaryCollar.toBoundaryCollar S.rho S.rho_pos :=
  S.cusp_spec.2.2.1

theorem cuspHeightDerivative :
    boundaryCuspHeightDerivative βd εN S.boundaryCollar.toBoundaryCollar :=
  S.cusp_spec.2.2.2.1

theorem cuspGeodesicSecant :
    boundaryCuspGeodesicSecant δn w Λ S.boundaryCollar.toBoundaryCollar S.rho :=
  S.cusp_spec.2.2.2.2.1

theorem cuspPhysical :
    boundaryCuspPhysical βd δn w Λ S.boundaryCollar.toBoundaryCollar S.rho :=
  S.cusp_spec.2.2.2.2.2

theorem transportRank :
    boundaryTransportRank S.toBoundaryCompletion S.toBoundaryScale β :=
  S.transport_spec.1

theorem transportBall :
    boundaryTransportBall S.toBoundaryCompletion S.toBoundaryScale β Δ V b :=
  S.transport_spec.2.1

theorem transportZeroBall :
    boundaryTransportZeroBall S.toBoundaryCompletion S.toChartFamily :=
  S.transport_spec.2.2.1

theorem transportEdge :
    boundaryTransportEdge S.toBoundaryCompletion S.toChartFamily :=
  S.transport_spec.2.2.2.1

theorem transportCurvature :
    boundaryTransportCurvature S.toBoundaryCompletion S.toChartFamily :=
  S.transport_spec.2.2.2.2.1

theorem transportZeroBallMetrics :
    boundaryTransportZeroBallMetrics S.toBoundaryCompletion S.toChartFamily :=
  S.transport_spec.2.2.2.2.2.1

theorem transportAnnulus :
    boundaryTransportAnnulus S.toBoundaryCompletion S.toChartFamily :=
  S.transport_spec.2.2.2.2.2.2.1

theorem transportRadius :
    boundaryTransportRadius S.toBoundaryCompletion S.toChartFamily :=
  S.transport_spec.2.2.2.2.2.2.2

theorem cuspDichotomy :
    boundaryCuspDichotomy β βd εN S.boundaryCollar :=
  S.boundaryCollar.alternative

theorem zeroBallDisjointCusp :
    boundaryZeroBallDisjointCusp β βd εN S.boundaryCollar S.toBoundaryCompletion
      S.toChartFamily := by
  rcases S.geometric_cases with hA | ⟨hB, hC, hD⟩
  · exact Or.inl hA
  · exact Or.inr hC

theorem zeroBallDisjointBlocks :
    boundaryZeroBallDisjointBlocks β βd εN S.boundaryCollar S.toBoundaryCompletion
      S.toChartFamily := by
  rcases S.geometric_cases with hA | ⟨hB, hC, hD⟩
  · exact Or.inl hA
  · exact Or.inr hD

end BoundarySupplyCore

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz θ W g δn n B oM)

theorem circleHeightAlignment :
    boundaryCircleHeightAlignment θ S.boundaryCollar.toBoundaryCollar S.toBoundaryCompletion S.toBoundaryScale
      S.toChartFamily :=
  S.ba_spec.1

theorem edgeHeightAlignment :
    boundaryEdgeHeightAlignment θ S.boundaryCollar.toBoundaryCollar S.toBoundaryCompletion S.toBoundaryScale
      S.toChartFamily :=
  S.ba_spec.2.1

theorem slimHeightAlignment :
    boundarySlimHeightAlignment θ S.boundaryCollar.toBoundaryCollar S.toBoundaryCompletion S.toBoundaryScale
      S.toChartFamily :=
  S.ba_spec.2.2

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
