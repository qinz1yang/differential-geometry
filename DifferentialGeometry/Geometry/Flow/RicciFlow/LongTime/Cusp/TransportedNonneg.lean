import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.TransportedBand
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Topology.Closure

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
  exact Set.not_mem_closure_of_isOpen_of_lt_of_le
    (S := metricScalarAt (postMetric F.observation s))
    (O := cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹)
    (B := S) (a := 0) (b := 0)
    (isOpen_collar M.model (M.exterior.after_cores.trans hs)) le_rfl hneg hS
    (transported_mem_collar M hs θ)

theorem transported_not_mem_of_scalar_nonneg
    (M : PrescribedCuspMeridianTop cores) {s : ℝ} (hs : M.exterior.start ≤ s)
    (hneg : ∀ p ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0)
    {ι : Type*} (S : ι → Set (postStage F.observation s).Carrier)
    (hS : ∀ b, ∀ p ∈ S b, 0 ≤ metricScalarAt (postMetric F.observation s) p) (θ : loopCircle) :
    ∀ b, M.transported s hs θ ∉ S b := by
  intro b h
  exact (Set.not_mem_closure_of_isOpen_of_lt_of_le
    (S := metricScalarAt (postMetric F.observation s))
    (O := cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹)
    (B := S b) (a := 0) (b := 0)
    (isOpen_collar M.model (M.exterior.after_cores.trans hs)) le_rfl hneg (hS b)
    (transported_mem_collar M hs θ)) (subset_closure h)

end DifferentialGeometry.RicciFlow.LongTime
