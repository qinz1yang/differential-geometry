module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BoundaryWiringG2
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Derivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutBoundaryDerivativeBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem LateCutFamily.hT2_shape {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {slices : ℕ → RegularSlice F.observation}
    (L : DifferentialGeometry.RicciFlow.LongTime.LateCutFamily F K slices) :
    ∃ N : ℕ, ∀ j, N ≤ j → ∀ c i, L.thin j c i →
      ∀ p : ((L.decomposition j c).component i).Carrier,
        ENNReal.ofReal 10 <
          distanceToBoundary ((L.decomposition j c).component i) (L.metric j c i) p →
      ∃ p' : (slices j).stage.Carrier,
        (curvatureRadius (L.metric j c i) p ≠ ⊤ →
          ∃ z ∈ connectedComponent p',
            ¬ SectionalBoundedBelowAt (slices j).normalizedMetric z 0) ∧
        ∀ r : ℝ, 0 < r → r ≤ 9 →
          (ENNReal.ofReal r < curvatureRadius (L.metric j c i) p →
            ∀ q ∈ riemannianBallOf (slices j).normalizedMetric p' r,
              SectionalBoundedBelowAt (slices j).normalizedMetric q (-(r ^ 2)⁻¹)) ∧
          (∀ w : ℝ, 0 < w →
            ENNReal.ofReal (w * r ^ 3) ≤ ballVolume (L.metric j c i) p r →
            ENNReal.ofReal (w * r ^ 3) ≤ ballVolume (slices j).normalizedMetric p' r) ∧
          (∀ k : ℕ, ∀ q ∈ riemannianBallOf (L.metric j c i) p r,
            ∃ q' ∈ riemannianBallOf (slices j).normalizedMetric p' r,
              curvatureDerivativeNorm (L.metric j c i) k q =
                curvatureDerivativeNorm (slices j).normalizedMetric k q') :=
  LongTime.LateCutFamily.normalized_interior_scale L (collarNegativePlane K)

theorem late_derivative_tests_of_flow {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (L : DifferentialGeometry.RicciFlow.LongTime.LateCutFamily F K slices)
    (hT3 : ∀ w : ℝ, 0 < w → w < euclideanThreeUnitBallVolume → ∀ b : ℝ, 0 < b →
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ c i, L.thin j c i →
        ∀ p : ((L.decomposition j c).component i).Carrier,
          ENNReal.ofReal 10 <
            distanceToBoundary ((L.decomposition j c).component i) (L.metric j c i) p →
          ∀ r : ℝ, 0 < r → ENNReal.ofReal r < curvatureRadius (L.metric j c i) p →
            ENNReal.ofReal (w * r ^ 3) ≤ ballVolume (L.metric j c i) p r → r < b)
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
    L.hasEventualDerivativeBounds :=
  hasEventualDerivativeBounds_of_thinEstimates F K hK δ hadm hdec slices htimes hnonempty L
    (DifferentialGeometry.RicciFlow.LongTime.LateCutFamily.exists_eventual_nearBoundary_derivative_bound L) (LateCutFamily.hT2_shape L) hT3 hW1

end DifferentialGeometry.RicciFlow.LongTime
