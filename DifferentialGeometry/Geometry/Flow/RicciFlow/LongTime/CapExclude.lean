import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HAbs
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BarrierEvent
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PrefixTrace
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedTrace
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeedTracedRegion
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedFromSeeds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedLocalSeeds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceRegionBarrier
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
  DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem exists_regularCrossing_of_nc {H : ObservedHistory.{u}} {j : Fin H.eventCount}
    {pp : CutoffParameters} (R : GeometricCutoffRecord H j pp) {Dc c₀ S age θ : ℝ}
    (hc₀ : 0 < c₀) (hage0 : 0 ≤ age)
    (hcap : ∀ (b : (H.event j).RetainedBoundaryIndex) (z : ThreeBall),
      ∃ x : standardCapWindow pp.modelRadius, ‖x.val‖ < Dc + 1 ∧
        (R.static b).window x = (R.static b).inclusion ((R.static b).witness.cap z))
    (hscale : ∀ (b : (H.event j).RetainedBoundaryIndex) (x : standardCapWindow pp.modelRadius),
      ‖x.val‖ < Dc + 1 →
        c₀ * (R.static b).neck.scale ≤ metricScalarAt (H.event j).outputMetric ((R.static b).window x))
    (q : (H.stage j.succ).Carrier) (hq : metricScalarAt (H.event j).outputMetric q ≤ S)
    (hage : age * S ≤ c₀ * θ)
    (hno : ¬ ∃ (b : (H.event j).RetainedBoundaryIndex) (x : standardCapWindow pp.modelRadius),
      (R.static b).window x = q ∧ ‖x.val‖ < Dc + 1 ∧ age ≤ θ * ((R.static b).neck.scale)⁻¹) :
    ∃ p' : (H.stage j.castSucc).Carrier, (H.event j).RegularCrossing p' q := by
  rcases R.exists_regularCrossing_or_exists_cap q with h | ⟨b, z, hz⟩
  · exact h
  · exfalso
    obtain ⟨x, hx, hwx⟩ := hcap b z
    apply hno
    refine ⟨b, x, hwx.trans hz.symm, hx, ?_⟩
    have hsc := hscale b x hx
    have hqs : metricScalarAt (H.event j).outputMetric ((R.static b).window x) ≤ S := by
      rw [hwx, ← hz]; exact hq
    have hpos := (R.static b).neck.scale_pos
    have h1 : c₀ * (R.static b).neck.scale ≤ S := hsc.trans hqs
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have h2 : c₀ * (age * (R.static b).neck.scale) ≤ c₀ * θ := by
      nlinarith only [mul_le_mul_of_nonneg_left h1 hage0, hage]
    exact le_of_mul_le_mul_left h2 hc₀

end DifferentialGeometry.RicciFlow.LongTime
