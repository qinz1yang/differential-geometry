import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.TransportedBand
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section

open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem transported_not_mem_closure_of_scalar_nonneg
    (M : PrescribedCuspMeridianTop cores) {s : ℝ} (hs : M.exterior.start ≤ s)
    (hneg : ∀ p ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0)
    {S : Set (postStage F.observation s).Carrier}
    (hS : ∀ p ∈ S, 0 ≤ metricScalarAt (postMetric F.observation s) p) (θ : loopCircle) :
    M.transported s hs θ ∉ closure S := by
  intro hcl
  obtain ⟨p, hpO, hpS⟩ := mem_closure_iff.mp hcl _
    (isOpen_collar M.model (M.exterior.after_cores.trans hs))
    (transported_mem_collar M hs θ)
  linarith [hneg p hpO, hS p hpS]

theorem transported_not_mem_of_scalar_nonneg
    (M : PrescribedCuspMeridianTop cores) {s : ℝ} (hs : M.exterior.start ≤ s)
    (hneg : ∀ p ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0)
    {ι : Type*} (S : ι → Set (postStage F.observation s).Carrier)
    (hS : ∀ b, ∀ p ∈ S b, 0 ≤ metricScalarAt (postMetric F.observation s) p) (θ : loopCircle) :
    ∀ b, M.transported s hs θ ∉ S b := fun b h =>
  transported_not_mem_closure_of_scalar_nonneg M hs hneg (hS b) θ (subset_closure h)

end DifferentialGeometry.RicciFlow.LongTime
