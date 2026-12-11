module

public import Mathlib.Analysis.Real.Pi.Bounds
public import DifferentialGeometry.Geometry.Collapse.CuspBoundaryDerivativeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BoundaryWiringG2
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Derivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargeTriggerMain

public section

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold Set
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem LateCutFamily.exists_eventual_collar_localization
    {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices) :
    ∃ N : ℕ, ∀ j, N ≤ j → ∀ C i, L.thin j C i →
      ∀ p : ((L.decomposition j C).component i).Carrier,
        distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p ≤
          ENNReal.ofReal 10 →
        ∃ (B : NearlyCuspidalBoundary ((L.decomposition j C).component i)
            (L.metric j C i) (K + 4) (1 / 10000)) (a : Fin B.count) (y : Topology.Torus),
          (B.collar a).toFun (y, halfZero) ∈
            ((L.decomposition j C).component i).model.boundary
              ((L.decomposition j C).component i).Carrier ∧
          (B.collar a).toFun (y, halfZero) ∈ B.component a ∧
          riemannianEDistOf (L.metric j C i) p ((B.collar a).toFun (y, halfZero)) <
            ENNReal.ofReal 11 ∧
          DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius (L.metric j C i) p ≤ ENNReal.ofReal 13 ∧
          ∀ r : ℝ, 0 < r → ENNReal.ofReal r < DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius (L.metric j C i) p →
            r < 13 ∧ riemannianBallOf (L.metric j C i) p r ⊆
              (B.collar a).toFun '' {x : CuspHalfSpace | x.2.val 0 < 25} := by
  obtain ⟨N, hN⟩ := L.alternatives (1 / 10000) (by norm_num) (by
    dsimp only [DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume]
    nlinarith [Real.pi_gt_three])
  refine ⟨N, ?_⟩
  intro j hj C i hi p hp
  obtain ⟨A⟩ := hN j hj C
  cases A i with
  | hyperbolic hnot _ _ => exact (hnot hi).elim
  | nonnegative hnot _ _ => exact (hnot hi).elim
  | thin _ hgeometry =>
    rcases hgeometry with ⟨hclosed, _⟩ | ⟨⟨B⟩, _⟩
    · rw [distanceToBoundary_eq_top_of_boundary_empty _ _ hclosed] at hp
      exact ((not_le_of_gt ENNReal.ofReal_lt_top) hp).elim
    · obtain ⟨a, y, hboundary, hcomponent, hdist, hR, hballs⟩ :=
        exists_collar_localization_of_distanceToBoundary_le B (le_refl _) p hp
      refine ⟨B, a, y, hboundary, hcomponent, hdist, hR, ?_⟩
      intro r hr hrho
      obtain ⟨hr13, hball⟩ := hballs r hr hrho
      exact ⟨hr13, fun q hq => hball (by
      change riemannianEDistOf (L.metric j C i) p q ≤ ENNReal.ofReal r
      exact le_of_lt hq)⟩

theorem LateCutFamily.exists_eventual_nearBoundary_derivative_bound
    {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    {slices : ℕ → RegularSlice F.observation} (L : LateCutFamily F K slices) :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ j, N ≤ j → ∀ C i, L.thin j C i →
      ∀ p : ((L.decomposition j C).component i).Carrier,
        distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p ≤
          ENNReal.ofReal 10 →
      ∀ r : ℝ, 0 < r → ENNReal.ofReal r < DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius (L.metric j C i) p →
      ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf (L.metric j C i) p r,
        DifferentialGeometry.Geometry.Curvature.curvatureDerivativeNorm
          (L.metric j C i) k q ≤ A * (r ^ (k + 2))⁻¹ := by
  obtain ⟨A, hA, hbound⟩ := exists_bound_curvatureDerivativeNorm_near_cuspidalBoundary K
  obtain ⟨N, hN⟩ := L.exists_eventual_collar_localization
  refine ⟨A, hA, N, ?_⟩
  intro j hj C i hi p hp r hr hradius k hk q hq
  obtain ⟨B, _⟩ := hN j hj C i hi p hp
  exact hbound ((L.decomposition j C).component i) (L.metric j C i)
    B (le_refl _) p hp r hr hradius k hk q
    (by
      change riemannianEDistOf (L.metric j C i) p q ≤ ENNReal.ofReal r
      exact le_of_lt hq)

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem LateCutFamily.hT2_shape {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {slices : ℕ → RegularSlice F.observation}
    (L : DifferentialGeometry.RicciFlow.LongTime.LateCutFamily F K slices) :
    ∃ N : ℕ, ∀ j, N ≤ j → ∀ c i, L.thin j c i →
      ∀ p : ((L.decomposition j c).component i).Carrier,
        ENNReal.ofReal 10 <
          distanceToBoundary ((L.decomposition j c).component i) (L.metric j c i) p →
      ∃ p' : (slices j).stage.Carrier,
        (CurvatureRadius.curvatureRadius (L.metric j c i) p ≠ ⊤ →
          ∃ z ∈ connectedComponent p',
            ¬ SectionalBoundedBelowAt (slices j).normalizedMetric z 0) ∧
        ∀ r : ℝ, 0 < r → r ≤ 9 →
          (ENNReal.ofReal r < CurvatureRadius.curvatureRadius (L.metric j c i) p →
            ∀ q ∈ riemannianBallOf (slices j).normalizedMetric p' r,
              SectionalBoundedBelowAt (slices j).normalizedMetric q (-(r ^ 2)⁻¹)) ∧
          (∀ w : ℝ, 0 < w →
            ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (L.metric j c i) p r →
            ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (slices j).normalizedMetric p' r) ∧
          (∀ k : ℕ, ∀ q ∈ riemannianBallOf (L.metric j c i) p r,
            ∃ q' ∈ riemannianBallOf (slices j).normalizedMetric p' r,
              curvatureDerivativeNorm (L.metric j c i) k q =
                curvatureDerivativeNorm (slices j).normalizedMetric k q') :=
  LongTime.LateCutFamily.normalized_interior_scale L (collarNegativePlane K)

theorem late_derivative_tests_of_flow {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (L : DifferentialGeometry.RicciFlow.LongTime.LateCutFamily F K slices)
    (hT3 : ∀ w : ℝ, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → ∀ b : ℝ, 0 < b →
      ∃ N : ℕ, ∀ j, N ≤ j → ∀ c i, L.thin j c i →
        ∀ p : ((L.decomposition j c).component i).Carrier,
          ENNReal.ofReal 10 <
            distanceToBoundary ((L.decomposition j c).component i) (L.metric j c i) p →
          ∀ r : ℝ, 0 < r → ENNReal.ofReal r < CurvatureRadius.curvatureRadius (L.metric j c i) p →
            ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (L.metric j c i) p r → r < b)
    (hW1 : ∃ (b T C : ℝ → ℝ), (∀ w : ℝ, 0 < w → 0 < b w) ∧ (∀ w, 0 < C w) ∧
      ∀ w : ℝ, 0 < w → ∀ s : RegularSlice F.observation, T w ≤ s.time →
      ∀ (p : s.stage.Carrier) (r : ℝ), 0 < r → r ≤ b w →
        (∃ z ∈ connectedComponent p,
          ¬ SectionalBoundedBelowAt s.normalizedMetric z 0) →
        (∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          SectionalBoundedBelowAt s.normalizedMetric q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p r →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          curvatureDerivativeNorm s.normalizedMetric k q ≤ C w * (r ^ (k + 2))⁻¹) :
    L.hasEventualDerivativeBounds :=
  hasEventualDerivativeBounds_of_thinEstimates F K slices htimes L
    (DifferentialGeometry.RicciFlow.LongTime.LateCutFamily.exists_eventual_nearBoundary_derivative_bound L) (LateCutFamily.hT2_shape L) hT3 hW1

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow.LongTime Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hasEventualDerivativeBounds_of_normalized_curvature_derivative_bound {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (L : DifferentialGeometry.RicciFlow.LongTime.LateCutFamily F K slices)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ H : AnalyticSurgeryProfile F δ, ∀ (S : LatePointSequence F) (a v Lr : ℝ),
      SeedHyperbolicOnFixedBallsSeq H hdec hneg S a v Lr)
    (hW1 : ∃ (b T C : ℝ → ℝ), (∀ w : ℝ, 0 < w → 0 < b w) ∧ (∀ w, 0 < C w) ∧
      ∀ w : ℝ, 0 < w → ∀ s : RegularSlice F.observation, T w ≤ s.time →
      ∀ (p : s.stage.Carrier) (r : ℝ), 0 < r → r ≤ b w →
        (∃ z ∈ connectedComponent p,
          ¬ SectionalBoundedBelowAt s.normalizedMetric z 0) →
        (∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          SectionalBoundedBelowAt s.normalizedMetric q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p r →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          curvatureDerivativeNorm s.normalizedMetric k q ≤ C w * (r ^ (k + 2))⁻¹) :
    L.hasEventualDerivativeBounds := by
  obtain ⟨H⟩ := hadm
  exact late_derivative_tests_of_flow F K slices htimes L
    (LateCutFamily.largeVolumeTrigger_vanishes_of_seedHyperbolic F K δ hdec H hneg slices htimes L (hLTF03 H)) hW1

end DifferentialGeometry.RicciFlow.LongTime
