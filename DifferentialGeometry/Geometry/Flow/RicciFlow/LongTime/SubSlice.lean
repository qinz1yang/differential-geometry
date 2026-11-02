import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionTransport
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_tracedRegion_of_sliceTower {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (s : RegularSlice F.observation) {x0 : (s.history.stageAt (sliceTop s)).Carrier}
    {ρ τ K c : ℝ}
    (hwin : ∃ (a₁ : Icc (0 : ℝ) (sliceTowerHistory s).horizon)
      (hat : a₁ ≤ restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s))
      (X' : BackwardPointTrace (sliceTowerHistory s)
        ((sliceTowerHistory s).activeStage a₁)
        ((sliceTowerHistory s).activeStage
          (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)))
        ((sliceTowerHistory s).activeStage_mono hat)
        (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) x0)),
      (a₁ : ℝ) = c ∧
      ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a₁ ≤ w)
        (hwu : w ≤ restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)),
        (sliceTowerHistory s).isTracedRegion w
          (X'.point ((sliceTowerHistory s).activeStage w)
            ((sliceTowerHistory s).activeStage_mono haw)
            ((sliceTowerHistory s).activeStage_mono hwu)) ρ τ K) :
    ∃ (a : Icc (0 : ℝ) s.history.horizon) (hat : a ≤ sliceTop s)
      (X : BackwardPointTrace s.history (s.history.activeStage a)
        (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) x0),
      (a : ℝ) = c ∧ ∀ (u : Icc (0 : ℝ) s.history.horizon) (hau : a ≤ u)
        (hut : u ≤ sliceTop s),
        s.history.isTracedRegion u (X.point (s.history.activeStage u)
          (s.history.activeStage_mono hau) (s.history.activeStage_mono hut)) ρ τ K := by
  obtain ⟨a₁, hat₁, X', hc, hfam⟩ := hwin
  exact tracedFamily_slice_of_tower s (a := ⟨a₁.1, a₁.2.1, hat₁⟩) hat₁ hc X' hfam

end DifferentialGeometry.RicciFlow.LongTime
