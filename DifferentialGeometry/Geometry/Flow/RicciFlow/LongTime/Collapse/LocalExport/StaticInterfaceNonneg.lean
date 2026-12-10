module

public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Refinement
public import DifferentialGeometry.Geometry.Collapse.ClosedCutGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston.NonnegativeClassificationProof

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem HyperbolicOrCollapsed.hyperbolicOrGraph_or_closedGeometric
    {M : ConnectedClosedOrientedManifold.{u} 3} {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
    {D : TorusDecomposition M} {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ} {i : Fin D.components.count}
    (piece : HyperbolicOrCollapsed g D K A w₀ i)
    (collapse : ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
      (h : SmoothRiemannianMetric V.model V.Carrier),
      staticCollapseHypotheses V h K A w₀ → Nonempty (Geometrization.GraphPresentation.RawGraphPresentation V)) :
    Nonempty (HyperbolicOrGraph D.carrier D.components i) ∨
      ((D.component i).model.boundary (D.component i).Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure (D.component i).model (D.component i).Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) := by
  have instConn : ConnectedSpace (D.component i).Carrier := D.components.connected i
  cases piece with
  | hyperbolic geometry model_eq => exact Or.inl ⟨.hyperbolic geometry model_eq⟩
  | collapsed h _ hh =>
    obtain ⟨G⟩ := collapse (D.component i) h hh
    exact Or.inl ⟨.graph G⟩
  | nonnegative h _ hclosed hcurvature =>
    exact Or.inr ⟨hclosed,
      @DifferentialGeometry.Geometry.closed_nonnegative_sectional_classification
        (D.component i) instConn h hclosed hcurvature⟩

theorem HyperbolicOrCollapsed.nonempty_hyperbolicOrGraph_of_boundary_nonempty
    {M : ConnectedClosedOrientedManifold.{u} 3} {g : SmoothRiemannianMetric (𝓡 3) M.Carrier}
    {D : TorusDecomposition M} {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ} {i : Fin D.components.count}
    (piece : HyperbolicOrCollapsed g D K A w₀ i)
    (collapse : ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
      (h : SmoothRiemannianMetric V.model V.Carrier),
      staticCollapseHypotheses V h K A w₀ → Nonempty (Geometrization.GraphPresentation.RawGraphPresentation V))
    (hbd : ((D.component i).model.boundary (D.component i).Carrier).Nonempty) :
    Nonempty (HyperbolicOrGraph D.carrier D.components i) :=
  (piece.hyperbolicOrGraph_or_closedGeometric collapse).resolve_right
    fun h => hbd.ne_empty h.1

end DifferentialGeometry.Geometry.Collapse
