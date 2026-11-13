module

public import DifferentialGeometry.Geometry.Collapse.Boundary.Charts
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelForget
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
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
