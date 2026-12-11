module

public import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowFlowPushforward
public import DifferentialGeometry.Geometry.Neck.StaticCap
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem ball_subset_image_capWindow_of_scaled_lower {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) {D : ℝ} (Ξ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D → M)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ) (hinj : Injective Ξ)
    (z₀ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) {r lam Lc : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hLc : 0 < Lc)
    (hroom : ‖z₀.val‖ + r < D + 1)
    (hlower : ∀ (u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel u),
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)).inner u v v ≤
        Lc ^ 2 * (localPullMetric (scaleMetric lam hlam g) Ξ hΞ).inner u v v) :
    riemannianBallOf g (Ξ z₀) (r / (Lc * Real.sqrt lam)) ⊆
      Ξ '' {u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖u.val‖ ≤ ‖z₀.val‖ + r} := by
  have hradial : riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric z₀.val r ⊆
      {y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace | ‖y‖ ≤ ‖z₀.val‖ + r} := by
    intro y hy
    have hd := (Geometry.Neck.StandardCap.radial_difference_le_edist z₀.val y).trans hy
    have hab := (ENNReal.ofReal_le_ofReal_iff hr.le).mp hd
    change ‖y‖ ≤ ‖z₀.val‖ + r
    calc
      ‖y‖ = (‖y‖ - ‖z₀.val‖) + ‖z₀.val‖ := (sub_add_cancel _ _).symm
      _ ≤ r + ‖z₀.val‖ := add_le_add ((le_abs_self _).trans hab) le_rfl
      _ = ‖z₀.val‖ + r := add_comm _ _
  have hsource : riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric z₀.val r ⊆
      (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := fun y hy => by
    change ‖y‖ < D + 1
    exact (hradial hy).trans_lt hroom
  have hcompact : IsCompact (riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric z₀.val r) :=
    Geometry.Neck.StandardCap.isCompact_metric_closedBall z₀.val r.toNNReal
  have hcap := DifferentialGeometry.Geometry.Comparison.ball_subset_image_of_metric_lower_on_opens
    (scaleMetric lam hlam g) DifferentialGeometry.Geometry.Neck.metric (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) Ξ hΞ hinj z₀ hr hLc
    hcompact hsource fun u _ v => by
      have h := hlower u v
      rwa [localPullMetric_inner] at h
  have hsqrt : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hrad : Real.sqrt lam * (r / (Lc * Real.sqrt lam)) = r / Lc := by
    calc
      Real.sqrt lam * (r / (Lc * Real.sqrt lam)) =
          (r * Real.sqrt lam) / (Lc * Real.sqrt lam) := by
        rw [← mul_div_assoc, mul_comm (Real.sqrt lam) r]
      _ = r / Lc := mul_div_mul_right r Lc (ne_of_gt hsqrt)
  intro y hy
  rw [← riemannianBallOf_scaleMetric lam hlam g, hrad] at hy
  obtain ⟨u, hu, rfl⟩ := hcap hy
  exact ⟨u, hradial hu, rfl⟩

universe u

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.ball_subset_image_backwardSurvivor_capWindow (H : EventData.ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) {s : ℝ}
    (G : (H.stage last).IncomingSlab (H.time last) s)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage last).Carrier) {D : ℝ}
    (Ξ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G)
    (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ξ) (hinj : Injective Ξ)
    (z₀ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) {r lam Lc : ℝ} (hr : 0 < r) (hlam : 0 < lam) (hLc : 0 < Lc)
    (hroom : ‖z₀.val‖ + r < D + 1)
    (hlower : ∀ (u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D) (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel u),
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D)).inner u v v ≤
        Lc ^ 2 * (localPullMetric (scaleMetric lam hlam g) (fun w => (Ξ w).val.val)
          (H.isLocalDiffeomorph_backwardSurvivorIncomingDomain_val_val first last hle G hΞ)).inner
            u v v) :
    riemannianBallOf g (Ξ z₀).val.val (r / (Lc * Real.sqrt lam)) ⊆
      (fun w => (Ξ w).val.val) '' {u : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D | ‖u.val‖ ≤ ‖z₀.val‖ + r} :=
  ball_subset_image_capWindow_of_scaled_lower g (fun w => (Ξ w).val.val)
    (H.isLocalDiffeomorph_backwardSurvivorIncomingDomain_val_val first last hle G hΞ)
    (H.injective_backwardSurvivorIncomingDomain_val_val first last hle G hinj) z₀ hr hlam hLc
    hroom hlower

end DifferentialGeometry.RicciFlow.Surgery.Topology
