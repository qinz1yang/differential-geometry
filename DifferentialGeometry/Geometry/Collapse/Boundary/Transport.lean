module

public import DifferentialGeometry.Geometry.Collapse.Boundary.Charts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {Bscale : BoundaryScale W g w Λ}

def boundaryTransportRank (M : BoundaryCompletion W g) (Bscale : BoundaryScale W g w Λ)
    (β : ℕ → ℝ) : Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  ∀ x : W.pieceInterior ⊤,
    ENNReal.ofReal 5 < distanceToBoundary W g x →
    scaledSplittingRank.{0, 0} (fun y : W.pieceInterior ⊤ => Bscale.rho y)
        (fun y => Bscale.rho_pos y) β x =
      @scaledSplittingRank.{0, 0} W.Carrier (inducedMetricSpace g) Bscale.rho Bscale.rho_pos β
        x

def boundaryTransportBall (M : BoundaryCompletion W g) (Bscale : BoundaryScale W g w Λ)
    (β : ℕ → ℝ) (Δ V b : ℝ) : Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  ∀ j : W.pieceInterior ⊤,
    ENNReal.ofReal 10 < distanceToBoundary W g j →
    Subtype.val '' Metric.ball j
        (4 * (2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j) =
      riemannianBallOf g j.val
        (4 * (2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j) ∧
    ∀ y ∈ Metric.ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j),
      ∀ z ∈ Metric.ball j ((2010000 + 2000000 * Δ + 400 * V + (β 1)⁻¹ + b⁻¹) * Bscale.rho j),
        riemannianEDistOf g y.val z.val = edist y z

def boundaryTransportZeroBall (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) : Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  ∀ z (hz : z ∈ F.zero.centres),
    Subtype.val '' Metric.ball z (F.zero.zero z hz).radius =
      riemannianBallOf g z.val (F.zero.zero z hz).radius

def boundaryTransportEdge (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) : Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  ∀ j ∈ F.edgeB.centres, ∀ x ∈ Metric.ball j (200 * Δ * Bscale.rho j),
    Metric.infDist x (closure {y : W.pieceInterior ⊤ |
        @isEdgePoint.{0, 0} _ ((inducedMetricSpace M.metric).rescale (Bscale.rho y)⁻¹
          (inv_pos.mpr (Bscale.rho_pos y))) y Δ b' s'}) =
      @Metric.infDist W.Carrier (inducedMetricSpace g).toPseudoMetricSpace
        x.val (@closure W.Carrier _ {y : W.Carrier |
          @isEdgePoint.{0, 0} _ ((inducedMetricSpace g).rescale (Bscale.rho y)⁻¹
            (inv_pos.mpr (Bscale.rho_pos y))) y Δ b' s'})

def boundaryTransportCurvature (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) : Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  ∀ c (hc : c ∈ F.zero.centres),
    ∀ y ∈ riemannianBallOf g c.val (400 * (F.zero.zero c hc).radius),
    SectionalBoundedBelowAt g y
      (-((1 / 60) ^ 2 * ((F.zero.zero c hc).radius)⁻¹ ^ 2))

def boundaryTransportZeroBallMetrics (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) : Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  ∀ c (hc : c ∈ F.zero.centres),
    Subtype.val '' Metric.ball c (400 * (F.zero.zero c hc).radius) =
      riemannianBallOf g c.val (400 * (F.zero.zero c hc).radius) ∧
    ∀ y ∈ Metric.ball c (400 * (F.zero.zero c hc).radius),
      ∀ z ∈ Metric.ball c (400 * (F.zero.zero c hc).radius),
        riemannianEDistOf g y.val z.val = edist y z

def boundaryTransportAnnulus (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) : Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  ∀ c (hc : c ∈ F.zero.centres), ∀ q, (F.zero.zero c hc).radius / 10 ≤ dist c q →
    dist c q ≤ 10 * (F.zero.zero c hc).radius →
    (∀ x ∈ @Metric.ball _ ((inducedMetricSpace M.metric).rescale (Bscale.rho q)⁻¹
        (inv_pos.mpr (Bscale.rho_pos q))).toPseudoMetricSpace q (β 1)⁻¹,
      x ∈ Metric.ball c (11 * (F.zero.zero c hc).radius)) ∧
    ∀ (lam : ℝ) (hlam : 0 < lam), Λz ≤ lam →
      ∀ x ∈ @Metric.ball _ (((inducedMetricSpace M.metric).rescale
          ((F.zero.zero c hc).radius)⁻¹
          (inv_pos.mpr (F.zero.zero c hc).radius_pos)).rescale lam
          hlam).toPseudoMetricSpace q ζ⁻¹,
        x ∈ Metric.ball c (11 * (F.zero.zero c hc).radius)

def boundaryTransportRadius (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) : Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  ∀ c (hc : c ∈ F.zero.centres), ∀ q : W.Carrier,
    riemannianEDistOf g c.val q ≤
      ENNReal.ofReal (10 * (F.zero.zero c hc).radius) →
    T / 20 ≤ (F.zero.zero c hc).radius / Bscale.rho q

end DifferentialGeometry.Geometry.Collapse
