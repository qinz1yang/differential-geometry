import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainGateUniverseFinalJN74
import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctive

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem closedCollapseHypotheses_mono_control_A01 {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A A' : ℝ → ℝ} {w₀ : ℝ}
    (hAA' : ∀ w, A w ≤ A' w) (h : closedCollapseHypotheses W g K A w₀) :
    closedCollapseHypotheses W g K A' w₀ :=
  ⟨h.1, h.2.1, curvatureDerivativesControlled_mono_control hAA' h.2.2⟩

theorem a01_of_closed_final_A01 (K : ℕ) (hK : staticDerivativeOrder ≤ K) (A : ℝ → ℝ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ →
          Nonempty (RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨w₀, hw₀, hwu, hDI⟩ := pbr03_threshold_final_FCW K hK (fun w => max (A w) 1)
    (fun _ _ => lt_max_of_lt_right one_pos)
  exact ⟨w₀, hw₀, hwu, fun W _ g hfin hcol => finite_scales_disj_of_raw_or_aux_nonneg hDI W g hfin
    (closedCollapseHypotheses_mono_control_A01 (fun w => le_max_left (A w) 1) hcol)⟩

end DifferentialGeometry.Geometry.Collapse
