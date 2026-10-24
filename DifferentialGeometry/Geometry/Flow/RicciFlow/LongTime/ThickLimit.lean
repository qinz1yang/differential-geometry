import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitClosedness
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem thickSequence_hyperbolic_and_compact_and_eventually_noThickPoints {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v R : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v R)
    (w : ℝ)
    (hjets : ∀ S : LatePointSequence F, IsWThickSequence S w →
      ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in atTop, HasLocalCurvDerivBound
          (S.pointedSeq.connectedComponent.obj n) (S.pointedSeq.connectedComponent.obj n).basepoint R p C)
    (hinj : ∀ S : LatePointSequence F, IsWThickSequence S w →
      ∀ R : ℝ, 0 < R → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
        ∀ x : (S.pointedSeq.connectedComponent.obj n).M,
          riemannianEDistOf (S.pointedSeq.connectedComponent.obj n).metric
            (S.pointedSeq.connectedComponent.obj n).basepoint x ≤ ENNReal.ofReal R →
          HasInjRadiusAt (S.pointedSeq.connectedComponent.obj n) x η) :
    ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w ∧
    ThickLimitsSequentiallyCompact Hp hdec hneg w ∧
    (0 < w → (∀ M : FiniteVolumeHyperbolicModel.{u}, ¬ IsWThickLimit F w M) →
      ∃ T : ℝ, ∀ s : RegularSlice F.observation, T < s.time → ∀ p : s.stage.Carrier,
        ¬ ∃ r : ℝ, 0 < r ∧ curvatureRadius s.normalizedMetric p = ENNReal.ofReal r ∧
          ENNReal.ofReal (w * r ^ 3) ≤ ballVolume s.normalizedMetric p r) := by
  have he := thickSequenceHasHyperbolicSubsequence Hp hdec hneg hLTF03 w hjets hinj
  exact ⟨he, actualThickLimitsSequentiallyCompact_of_extraction Hp hdec hneg w he,
    fun hw hempty => eventually_no_thick_points Hp hdec hneg w hw he hempty⟩

end DifferentialGeometry.RicciFlow.LongTime
