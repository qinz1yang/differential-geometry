import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargeTrigger
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargeVolumeTriggerVanishes
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.LongTime Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem late_derivative_tests_of_flow_allBranches {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (L : DifferentialGeometry.RicciFlow.LongTime.LateCutFamily F K slices)
    (hLTF03 : ∀ H : AnalyticSurgeryProfile F δ, ∀ hn : EventuallyNegativeScalar F,
      ∀ (S : LatePointSequence F) (a v Lr : ℝ),
        SeedHyperbolicOnFixedBallsSeq H hdec hn S a v Lr)
    (hW1 : ∃ (b T C : ℝ → ℝ), (∀ w : ℝ, 0 < w → 0 < b w) ∧ (∀ w, 0 < C w) ∧
      ∀ w : ℝ, 0 < w → ∀ s : RegularSlice F.observation, T w ≤ s.time →
      ∀ (p : s.stage.Carrier) (r : ℝ), 0 < r → r ≤ b w →
        (∃ z ∈ connectedComponent p,
          ¬ SectionalBoundedBelowAt s.normalizedMetric z 0) →
        (∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          SectionalBoundedBelowAt s.normalizedMetric q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ ballVolume s.normalizedMetric p r →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          curvatureDerivativeNorm s.normalizedMetric k q ≤ C w * (r ^ (k + 2))⁻¹) :
    L.hasEventualDerivativeBounds := by
  classical
  by_cases hn : EventuallyNegativeScalar F
  · exact hasEventualDerivativeBounds_of_normalized_curvature_derivative_bound F K hK δ hadm hdec slices htimes hnonempty L
      hn (fun H => hLTF03 H hn) hW1
  · obtain ⟨H⟩ := hadm
    have hvol := normalizedVolumeVanishes_of_not_eventuallyNegative H hn
    exact late_derivative_tests_of_flow F K hK δ ⟨H⟩ hdec slices htimes hnonempty L
      (LateCutFamily.largeVolumeTrigger_vanishes_of_volumeVanishes F K slices htimes L hvol) hW1

end DifferentialGeometry.RicciFlow.LongTime
