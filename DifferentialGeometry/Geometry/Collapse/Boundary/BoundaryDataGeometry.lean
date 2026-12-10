module

public import DifferentialGeometry.Geometry.Collapse.Boundary.Charts
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelForget
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveDichotomy

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Boundary.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {Bscale : BoundaryScale W g w Λ}

def LabelledWholeProduct {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {δn ε : ℝ}
    (P : BoundaryCollarWithProductOrSeparation W g K A δn ε) : Prop :=
  ∃ (i j : Fin P.cusp.count), i ≠ j ∧
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1)
      W.Carrier ∞,
      (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
        ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1

def boundaryCuspDichotomy (_β : ℕ → ℝ) (_βd _εN : ℝ)
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (_β 1) _βd _εN)) : Prop :=
  ((  ∃ (i j : Fin P.cusp.count), i ≠ j ∧
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1)
      W.Carrier ∞,
      (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
        ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1) ∨
  (  (∀ i j : Fin P.cusp.count, i ≠ j →
    Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
      ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
    Disjoint {x | P.level i x ≤ 90} {y | P.level j y ≤ 90} ∧
    ∀ x y, P.level i x ≤ 90 → P.level j y ≤ 90 →
      ENNReal.ofReal 1 ≤ riemannianEDistOf g x y)))

def boundaryZeroBallDisjointCusp (_β : ℕ → ℝ) (_βd _εN : ℝ)
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (_β 1) _βd _εN))
    (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  ((  ∃ (i j : Fin P.cusp.count), i ≠ j ∧
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1)
      W.Carrier ∞,
      (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
        ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1) ∨
  (  ∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
    Disjoint (riemannianBallOf g z.val (F.zero.zero z hz).radius)
      ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})))

def boundaryZeroBallDisjointBlocks (_β : ℕ → ℝ) (_βd _εN : ℝ)
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (_β 1) _βd _εN))
    (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  ((  ∃ (i j : Fin P.cusp.count), i ≠ j ∧
    ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1)
      W.Carrier ∞,
      (∀ p, D p ∈ P.cusp.component i ↔ p.2.1 = 0) ∧
        ∀ p, D p ∈ P.cusp.component j ↔ p.2.1 = 1) ∨
  (  Disjoint (⋃ z, ⋃ hz : z ∈ F.zero.centres,
      riemannianBallOf g z.val (F.zero.zero z hz).radius)
    (⋃ i, tsupport (P.toBoundaryCollar.block i))))

end DifferentialGeometry.Geometry.Collapse

end MoveDichotomy

section MoveHeightAlignment

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Boundary.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {w₀ εc : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

variable (θ : ℝ)
  (P : BoundaryCollar W g K A w₀ εc)
  (M : BoundaryCompletion W g) (Bscale : BoundaryScale W g w Λ)
  (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)

def boundaryCircleHeightAlignment : Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  ∀ (j : W.pieceInterior ⊤) (hj : j ∈ F.forgetZeroSublevelTypes.circle.centres)
    (bb : Fin P.cusp.count),
    (∃ x ∈ tsupport (P.block bb),
      riemannianEDistOf g j.val x < ENNReal.ofReal (10 * Bscale.rho j)) →
    ∃ Ab : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1),
      Ab.comp (ContinuousLinearMap.adjoint Ab) = ContinuousLinearMap.id ℝ _ ∧
      (∀ y : W.pieceInterior ⊤, dist y j < 10 * Bscale.rho j →
        ‖EuclideanSpace.single 0 ((P.height bb y - P.height bb j) / Bscale.rho j) -
          Ab ((let c := F.forgetZeroSublevelTypes.circle.chart j hj;
              letI := (inducedMetricSpace M.metric).rescale (Bscale.rho j)⁻¹
                  (inv_pos.mpr (Bscale.rho_pos j));
              c.coord y) -
            (let c := F.forgetZeroSublevelTypes.circle.chart j hj;
              letI := (inducedMetricSpace M.metric).rescale (Bscale.rho j)⁻¹
                  (inv_pos.mpr (Bscale.rho_pos j));
              c.coord j))‖ < θ) ∧
      ∀ x : W.pieceInterior ⊤, dist x j < 10 * Bscale.rho j → ∃ θ' < θ,
        ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ =>
              (P.height bb y - P.height bb j) / Bscale.rho j) x u -
          Ab (mvfderiv 𝓘(ℝ, E3) (let c := F.forgetZeroSublevelTypes.circle.chart j hj;
              letI := (inducedMetricSpace M.metric).rescale (Bscale.rho j)⁻¹
                  (inv_pos.mpr (Bscale.rho_pos j));
              c.coord) x u) 0| ≤
          θ' * Real.sqrt ((scaleMetric ((Bscale.rho j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (Bscale.rho_pos j)) 2) M.metric).inner x u u)

def boundaryEdgeHeightAlignment : Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  ∀ (j : W.pieceInterior ⊤) (hj : j ∈ F.forgetZeroSublevelTypes.edgeB.centres)
    (bb : Fin P.cusp.count),
    (∃ x ∈ tsupport (P.block bb),
      riemannianEDistOf g j.val x < ENNReal.ofReal (20 * Δ * Bscale.rho j)) →
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
      (∀ y : W.pieceInterior ⊤, dist y j < 20 * Δ * Bscale.rho j →
        |(P.height bb y - P.height bb j) / Bscale.rho j -
          a * (F.forgetZeroSublevelTypes.edgeB.coordOfMem j hj y -
            F.forgetZeroSublevelTypes.edgeB.coordOfMem j hj j)| < θ) ∧
      ∀ x : W.pieceInterior ⊤, dist x j < 20 * Δ * Bscale.rho j → ∃ θ' < θ,
        ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ =>
              (P.height bb y - P.height bb j) / Bscale.rho j) x u -
          a * mvfderiv 𝓘(ℝ, E3) (F.forgetZeroSublevelTypes.edgeB.coordOfMem j hj) x u| ≤
          θ' * Real.sqrt ((scaleMetric ((Bscale.rho j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (Bscale.rho_pos j)) 2) M.metric).inner x u u)

def boundarySlimHeightAlignment : Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  ∀ (j : W.pieceInterior ⊤) (hj : j ∈ F.forgetZeroSublevelTypes.slim.centres)
    (bb : Fin P.cusp.count),
    (∃ x ∈ tsupport (P.block bb),
      riemannianEDistOf g j.val x < ENNReal.ofReal (950000 * Δ * Bscale.rho j)) →
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
      (∀ y : W.pieceInterior ⊤, dist y j < 950000 * Δ * Bscale.rho j →
        |(P.height bb y - P.height bb j) / Bscale.rho j -
          a * ((F.forgetZeroSublevelTypes.slim.centre j hj).coord y -
            (F.forgetZeroSublevelTypes.slim.centre j hj).coord j)| < θ) ∧
      ∀ x : W.pieceInterior ⊤, dist x j < 950000 * Δ * Bscale.rho j → ∃ θ' < θ,
        ∀ u : TangentSpace 𝓘(ℝ, E3) x,
        |mvfderiv 𝓘(ℝ, E3)
            (fun y : W.pieceInterior ⊤ =>
              (P.height bb y - P.height bb j) / Bscale.rho j) x u -
          a * mvfderiv 𝓘(ℝ, E3) (F.forgetZeroSublevelTypes.slim.centre j hj).coord
            x u| ≤
          θ' * Real.sqrt ((scaleMetric ((Bscale.rho j)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (Bscale.rho_pos j)) 2) M.metric).inner x u u)

end DifferentialGeometry.Geometry.Collapse

end MoveHeightAlignment

section MoveTransport

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Comparison DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Boundary.connectedSpace_pieceInterior_top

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
        @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{0, 0} _ ((inducedMetricSpace M.metric).rescale (Bscale.rho y)⁻¹
          (inv_pos.mpr (Bscale.rho_pos y))) y Δ b' s'}) =
      @Metric.infDist W.Carrier (inducedMetricSpace g).toPseudoMetricSpace
        x.val (@closure W.Carrier _ {y : W.Carrier |
          @DifferentialGeometry.Geometry.Metric.Approximation.isEdgePoint.{0, 0} _ ((inducedMetricSpace g).rescale (Bscale.rho y)⁻¹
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

end MoveTransport

end
