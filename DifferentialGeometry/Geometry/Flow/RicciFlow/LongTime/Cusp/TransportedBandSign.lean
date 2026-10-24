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

theorem not_mem_closure_of_open_neg_nonneg {X : Type*} [TopologicalSpace X] (S : X → ℝ)
    {O B : Set X} (hO : IsOpen O) (hneg : ∀ x ∈ O, S x < 0) (hB : ∀ p ∈ B, 0 ≤ S p)
    {x : X} (hx : x ∈ O) : x ∉ closure B := by
  exact Set.not_mem_closure_of_isOpen_of_lt_of_le (S := S) (O := O) (B := B)
    (a := 0) (b := 0) hO le_rfl hneg hB hx

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem transported_not_mem_band_nonneg (M : PrescribedCuspMeridianTop cores) {s : ℝ}
    (hs : M.exterior.start ≤ s)
    (hneg : ∀ p ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0)
    {ι : Type*} (N : ι → Set (postStage F.observation s).Carrier)
    (Z : ι → (postStage F.observation s).Carrier → ℝ)
    (hR : ∀ b, ∀ p ∈ N b, |Z b p| < 20 → 0 ≤ metricScalarAt (postMetric F.observation s) p)
    (b : ι) (θ : loopCircle) :
    M.transported s hs θ ∉ closure {p | p ∈ N b ∧ |Z b p| < 20} :=
  Set.not_mem_closure_of_isOpen_of_lt_of_le
    (S := metricScalarAt (postMetric F.observation s))
    (O := cores.map M.model s (M.exterior.after_cores.trans hs) ''
      riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
        (cores.accuracy s)⁻¹)
    (B := {p | p ∈ N b ∧ |Z b p| < 20}) (a := 0) (b := 0)
    (isOpen_collar M.model (M.exterior.after_cores.trans hs)) le_rfl
    hneg (fun p hp => hR b p hp.1 hp.2) (transported_mem_collar M hs θ)

end DifferentialGeometry.RicciFlow.LongTime
