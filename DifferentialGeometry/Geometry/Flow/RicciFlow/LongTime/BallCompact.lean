module

public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Component
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricPullbackErrorCore

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology Set TopologicalSpace Manifold
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem isCompact_closedBall (H : FiniteVolumeHyperbolicModel.{u}) (ρ : ℝ) :
    IsCompact {x : H.Carrier | riemannianEDistOf H.metric H.basepoint x ≤ ENNReal.ofReal ρ} := by
  have : LocallyCompactSpace H.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) H.Carrier
  have hc := DifferentialGeometry.Geometry.RiemannianMetricComplete.isCompact_intrinsicClosedBall_connectedComponent
    H.metric H.complete.1 H.basepoint (connectedComponentPoint (I := 𝓡 3) H.basepoint) ρ
  have himg := hc.image continuous_subtype_val
  convert himg using 1
  ext x
  have hx : x ∈ (connectedComponentOpen (I := 𝓡 3) H.basepoint : Set H.Carrier) := by
    simp [connectedComponentOpen]
  simp only [Set.mem_ofPred_eq, mem_image]
  constructor
  · intro h
    exact ⟨⟨x, hx⟩, h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

end DifferentialGeometry.RicciFlow.LongTime
