module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapScalarExclusion
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem regularCrossing_of_budget {H : ObservedHistory.{u}} {j : Fin H.eventCount}
    {p : CutoffParameters} (R : GeometricCutoffRecord H j p) {C₀ B r : ℝ} (hC₀ : 0 < C₀)
    (hr : 0 < r) (hbud : 4 * B < C₀ ^ 2)
    (hscale : ∀ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      (R.static b).neck.scale / 2 ≤
        metricScalarAt (R.static b).witness.metric ((R.static b).witness.cap z))
    (hrc : p.recenterConstant * p.delta (H.time j.succ) ≤ 1 / 2)
    (hnom : ∀ h, C₀ * R.nominalRadius h ≤ r)
    (q : (H.stage j.succ).Carrier)
    (hq : metricScalarAt (H.event j).outputMetric q ≤ B / r ^ 2) :
    ∃ p' : (H.stage j.castSucc).Carrier, (H.event j).RegularCrossing p' q := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hlt : B / r ^ 2 < C₀ ^ 2 / (4 * r ^ 2) := by
    rw [div_lt_div_iff₀ hr2 (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hbud) hr2]
  exact exists_regularCrossing_of_scalar_lt R hC₀ hr hscale hrc hnom q (lt_of_le_of_lt hq hlt)

theorem ball_subset_interior_range {H : ObservedHistory.{u}} {j : Fin H.eventCount}
    {p : CutoffParameters} (R : GeometricCutoffRecord H j p) {C₀ B r : ℝ} (hC₀ : 0 < C₀)
    (hr : 0 < r) (hbud : 4 * B < C₀ ^ 2)
    (hscale : ∀ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      (R.static b).neck.scale / 2 ≤
        metricScalarAt (R.static b).witness.metric ((R.static b).witness.cap z))
    (hrc : p.recenterConstant * p.delta (H.time j.succ) ≤ 1 / 2)
    (hnom : ∀ h, C₀ * R.nominalRadius h ≤ r)
    (c : (H.stage j.succ).Carrier) {ρ : ℝ}
    (hball : ∀ q ∈ riemannianBallOf (H.event j).outputMetric c ρ,
      metricScalarAt (H.event j).outputMetric q ≤ B / r ^ 2) :
    riemannianBallOf (H.event j).outputMetric c ρ ⊆ interior (range (H.event j).oldOutput) := by
  apply interior_maximal _ (Geometry.Metric.isOpen_riemannianBallOf _ c ρ)
  intro q hq
  obtain ⟨p', hcross⟩ := regularCrossing_of_budget R hC₀ hr hbud hscale hrc hnom q (hball q hq)
  obtain ⟨x, -, -, hx⟩ := hcross
  exact ⟨x, hx⟩

end DifferentialGeometry.RicciFlow.LongTime
