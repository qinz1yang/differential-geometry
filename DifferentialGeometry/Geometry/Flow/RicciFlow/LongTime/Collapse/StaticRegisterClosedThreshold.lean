module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainGateUniverse
public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctive
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ThresholdDisjunctive

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem a01_of_closed (K : ℕ) (hK : staticDerivativeOrder ≤ K) (A : ℝ → ℝ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Riemannian.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ →
          Nonempty (RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨w₀, hw₀, hwu, hDI⟩ := exists_closed_graph_threshold K hK (fun w => max (A w) 1)
    (fun _ _ => lt_max_of_lt_right one_pos)
  exact ⟨w₀, hw₀, hwu, fun W _ g hfin hcol => finite_scales_disj_of_raw_or_aux_nonneg hDI W g hfin
    (closedCollapseHypotheses_mono_control (fun w => le_max_left (A w) 1) hcol)⟩

end DifferentialGeometry.Geometry.Collapse
