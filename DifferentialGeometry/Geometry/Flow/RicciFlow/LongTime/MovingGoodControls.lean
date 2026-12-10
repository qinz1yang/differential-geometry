module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CanonicalTimeControlSlab

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem incoming_control_of_good (H : EventData.ObservedHistory.{u})
    (j : Fin H.eventCount) (τ : Icc (0 : ℝ) H.horizon)
    (hact : H.activeStage τ = j.castSucc) (hleft : H.time j.castSucc < τ)
    (htop : (τ : ℝ) < H.horizon) {ε C1 C2 : ℝ} {Ct : ℝ≥0}
    (x : (H.stageAt τ).Carrier) (y : (H.stage j.castSucc).Carrier) (hxy : HEq x y)
    (hgood : H.HasSpatialCanonicalTimeControl ε C1 C2 Ct τ x) :
    |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic (τ : ℝ)) τ| ≤
        Ct * (H.event j).incoming.flow.scalar τ y ^ 2 ∧
      ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential (H.event j).incoming.flow τ y ξ| ≤
          C2 * (H.event j).incoming.flow.scalar τ y *
            Real.sqrt ((H.event j).incoming.flow.scalar τ y) *
            Real.sqrt (((H.event j).incoming.flow.metric τ).inner y ξ ξ) := by
  have hbound := hgood.2 (by simpa only [hact] using hleft) htop
  have hfun : (fun v => metricScalarAt (H.stageMetric (H.activeStage τ) v) x) =
      fun v => (H.event j).incoming.flow.scalar v y :=
    funext (fun v => Local.scalar_stage_eq j hact v x y hxy)
  rw [hfun, Local.scalar_stage_eq j hact τ x y hxy] at hbound
  obtain ⟨W, -⟩ := H.witness_of_stage j hact τ x y hxy hgood.1
  exact ⟨hbound, fun ξ => W.gradient ξ⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.incoming_controls_of_moving_good (H : EventData.ObservedHistory.{u})
    {Tn aSeed : Icc (0 : ℝ) H.horizon} (haT : aSeed ≤ Tn)
    {pT : (H.stageAt Tn).Carrier}
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
      (H.activeStage_mono haT) pT)
    {a t q ρ ε C1 C2 : ℝ} {Ct : ℝ≥0}
    (hgood : ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvT : v ≤ Tn),
      a ≤ (v : ℝ) → (v : ℝ) ≤ t →
      ∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
        (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
          (H.activeStage_mono hvT)) ρ,
      q ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) y →
        H.HasSpatialCanonicalTimeControl ε C1 C2 Ct v y)
    (j : Fin H.eventCount) (h1 : H.activeStage aSeed ≤ j.castSucc)
    (h2 : j.castSucc ≤ H.activeStage Tn)
    (hja : H.time j.castSucc < a) (htj : t < H.time j.succ)
    (hseedA : (aSeed : ℝ) ≤ a) (htT : t ≤ Tn) :
    ∀ w ∈ Ioo a t,
      ∀ y ∈ riemannianBallOf ((H.event j).incoming.flow.metric w)
        (seedTrace.point j.castSucc h1 h2) ρ,
      q < (H.event j).incoming.flow.scalar w y →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic w) w| ≤
          Ct * (H.event j).incoming.flow.scalar w y ^ 2 ∧
        ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
          |Evolution.Curvature.scalarDifferential (H.event j).incoming.flow w y ξ| ≤
            C2 * (H.event j).incoming.flow.scalar w y *
              Real.sqrt ((H.event j).incoming.flow.scalar w y) *
              Real.sqrt (((H.event j).incoming.flow.metric w).inner y ξ ξ) := by
  intro w hw y hy hR
  have hw0 : 0 ≤ w := (H.time_nonneg _).trans (hja.trans hw.1).le
  have hwT : w ≤ Tn := hw.2.le.trans htT
  let τ : Icc (0 : ℝ) H.horizon := ⟨w, hw0, hwT.trans Tn.2.2⟩
  have hact : H.activeStage τ = j.castSucc :=
    H.activeStage_eq_castSucc j τ (hja.trans hw.1).le (hw.2.trans htj)
  let x : (H.stageAt τ).Carrier :=
    cast (congrArg (fun m => (H.stage m).Carrier) hact.symm) y
  have hxy : HEq x y := cast_heq _ _
  have hav : aSeed ≤ τ := hseedA.trans hw.1.le
  have hvT : τ ≤ Tn := hwT
  have hseed := DifferentialGeometry.RicciFlow.Surgery.Topology.BackwardPointTrace.point_heq seedTrace hact (H.activeStage_mono hav)
    (H.activeStage_mono hvT) h1 h2
  have hball : x ∈ riemannianBallOf (H.stageMetric (H.activeStage τ) τ)
      (seedTrace.point (H.activeStage τ) (H.activeStage_mono hav)
        (H.activeStage_mono hvT)) ρ := by
    change riemannianEDistOf _ _ _ < _
    rw [Local.edist_stage_eq j hact w _ x _ y hseed hxy]
    exact hy
  have hR' : q ≤ metricScalarAt (H.stageMetric (H.activeStage τ) τ) x :=
    hR.le.trans_eq (Local.scalar_stage_eq j hact w x y hxy).symm
  have hG := hgood τ hav hvT hw.1.le hw.2.le x hball hR'
  exact incoming_control_of_good H j τ hact (hja.trans hw.1)
    (hw.2.trans_le (htT.trans Tn.2.2)) x y hxy hG

end DifferentialGeometry.RicciFlow.LongTime
