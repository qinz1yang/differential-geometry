module

public import DifferentialGeometry.Geometry.Collapse.BoundaryParameterThresholds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupply
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProduct
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Rim
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ} {βd εN : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {B : NearlyCuspidalBoundary W g K δn}

theorem labelledCertificate_of_cuspComponents
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (hcusp : P.cusp = B)
    (h : ∃ Et : BoundaryTori W P.cusp.count,
      Nonempty {D : DecompositionCertificate W Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = P.cusp.component i) :
    ∃ Et : BoundaryTori W B.count,
      Nonempty {D : DecompositionCertificate W Et // D.RimProduct} ∧
        ∀ i, range (Et.torusMap i) = B.component i := by
  rw [← hcusp]
  exact h

attribute [local instance] BoundaryStandingSequence.conn

end DifferentialGeometry.Geometry.Collapse
