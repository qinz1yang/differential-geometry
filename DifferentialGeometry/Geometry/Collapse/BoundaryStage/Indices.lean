module

public import DifferentialGeometry.Geometry.Collapse.Boundary.Charts
public import DifferentialGeometry.Geometry.Metric.BlockMap
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

abbrev BoundaryAmbient (ι κ : Type) : Type :=
  BlockSpace (fun _ : ι ⊕ κ => ℝ²)

abbrev BoundaryIntTag
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    Type :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  F.circle.finite_centres.toFinset ⊕ F.slim.finite_centres.toFinset ⊕
    F.edgeB.finite_centres.toFinset ⊕ F.zero.finite_centres.toFinset ⊕ Bool

abbrev scaleTag
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) :=
  .inr (.inr (.inr (.inr false)))

abbrev edgeTag
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) :=
  .inr (.inr (.inr (.inr true)))

abbrev CircleIdx
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    Type :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  F.circle.finite_centres.toFinset

abbrev SlimIdx
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    Type :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  F.slim.finite_centres.toFinset

abbrev EdgeIdx
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    Type :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  F.edgeB.finite_centres.toFinset

abbrev MarkerIdx
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    Type :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  F.circle.finite_centres.toFinset ⊕ F.slim.finite_centres.toFinset ⊕
    F.edgeB.finite_centres.toFinset

abbrev ZeroIdx
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    Type :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  F.zero.finite_centres.toFinset

noncomputable instance decEqBoundaryIntTag
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    DecidableEq (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) :=
  Classical.decEq _

end DifferentialGeometry.Geometry.Collapse.BoundaryStage
