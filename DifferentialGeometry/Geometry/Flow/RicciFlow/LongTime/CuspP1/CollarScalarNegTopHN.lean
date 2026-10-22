import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.CollarScalarNegHN
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.TransportedBandSignIM6
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.HgammaScalarIM6

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}

theorem PersistentHyperbolicCores.eventually_scalar_neg_on_collar_HN
    (cores : PersistentHyperbolicCores F K) :
    ∃ T₁ : ℝ, ∀ (i : Fin cores.count) (s : ℝ) (hs : cores.start ≤ s), T₁ ≤ s →
      ∀ p ∈ cores.map i s hs '' riemannianBallOf (cores.model i).metric
        (cores.model i).basepoint (cores.accuracy s)⁻¹,
        metricScalarAt (postMetric F.observation s) p < 0 := by
  obtain ⟨T, hT⟩ := cores.accuracy_decay (1 / 2000) (by norm_num)
  exact ⟨T, fun i s hs hTs => cores.scalar_neg_on_collar_of_accuracy_HN i hs (hT s hTs).le⟩

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

theorem PrescribedCuspMeridianTop_CPQ.eventually_scalar_neg_on_collar_HN
    (M : PrescribedCuspMeridianTop_CPQ cores) :
    ∃ T₁ : ℝ, ∀ (s : ℝ) (hs : M.exterior.start ≤ s), T₁ ≤ s →
      ∀ p ∈ cores.map M.model s (M.exterior.after_cores.trans hs) ''
        riemannianBallOf (cores.model M.model).metric (cores.model M.model).basepoint
          (cores.accuracy s)⁻¹, metricScalarAt (postMetric F.observation s) p < 0 := by
  obtain ⟨T₁, hT⟩ := cores.eventually_scalar_neg_on_collar_HN
  exact ⟨T₁, fun s hs hTs => hT M.model s (M.exterior.after_cores.trans hs) hTs⟩

end DifferentialGeometry.RicciFlow.LongTime
