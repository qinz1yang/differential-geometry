module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BoundaryWiringG2
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargeTrigger
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargeTriggerTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarNonnegativeBranch

public section

section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem LateCutFamily.largeVolumeTrigger_vanishes_of_volumeVanishes
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (L : DifferentialGeometry.RicciFlow.LongTime.LateCutFamily F K slices)
    (hvol0 : NormalizedVolumeVanishes F) :
    ∀ w : ℝ, 0 < w → w < CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume →
    ∀ b : ℝ, 0 < b →
      ∃ N : ℕ, ∀ j, N ≤ j →
      ∀ c i, L.thin j c i →
      ∀ p : ((L.decomposition j c).component i).Carrier,
        ENNReal.ofReal 10 <
          distanceToBoundary ((L.decomposition j c).component i) (L.metric j c i) p →
      ∀ r : ℝ, 0 < r →
        ENNReal.ofReal r < CurvatureRadius.curvatureRadius (L.metric j c i) p →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (L.metric j c i) p r →
        r < b := by
  intro w hw _ b hb
  obtain ⟨N₂, hN₂⟩ := LongTime.LateCutFamily.interior_scale_core L
    (collarNegativePlane K)
  obtain ⟨T, hT⟩ := hvol0 (w * b ^ 3) (mul_pos hw (pow_pos hb _))
  refine ⟨max N₂ (Nat.ceil T), ?_⟩
  intro j hj c i hi p hp r hr hscale hvol
  have hD := (hN₂ j ((le_max_left _ _).trans hj) c i hi p hp).2.1
  have htransfer := (LongTime.LateCutFamily.cutPiece_normalized_transfer_hd L j c i p r hr
    (hscale.trans hD)).2.1
  have htime : T ≤ (slices j).time :=
    (Nat.le_ceil T).trans ((by exact_mod_cast (le_max_right N₂ (Nat.ceil T)).trans hj :
      (Nat.ceil T : ℝ) ≤ (j : ℝ)).trans (htimes j).le)
  have hsmall := hT (slices j) htime
  have hball : DifferentialGeometry.Geometry.Measure.ballVolume (slices j).normalizedMetric
      (cutPieceMap (L.decomposition j c) i p).val r ≤ normalizedTotalVolume (slices j) :=
    measure_mono (subset_univ _)
  by_contra hnot
  have hbr : b ≤ r := not_lt.mp hnot
  have hpoly : w * b ^ 3 ≤ w * r ^ 3 := by gcongr
  have hle : ENNReal.ofReal (w * b ^ 3) ≤ normalizedTotalVolume (slices j) := by
    calc _ ≤ ENNReal.ofReal (w * r ^ 3) := ENNReal.ofReal_le_ofReal hpoly
      _ ≤ DifferentialGeometry.Geometry.Measure.ballVolume (L.metric j c i) p r := hvol
      _ = _ := htransfer
      _ ≤ _ := hball
  exact (not_lt_of_ge hle) hsmall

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

theorem late_derivative_tests_of_flow_allBranches {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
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
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p r →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          curvatureDerivativeNorm s.normalizedMetric k q ≤ C w * (r ^ (k + 2))⁻¹) :
    L.hasEventualDerivativeBounds := by
  classical
  by_cases hn : EventuallyNegativeScalar F
  · exact hasEventualDerivativeBounds_of_normalized_curvature_derivative_bound F K δ hadm hdec slices htimes L
      hn (fun H => hLTF03 H hn) hW1
  · obtain ⟨H⟩ := hadm
    have hvol := normalizedVolumeVanishes_of_not_eventuallyNegative H hn
    exact late_derivative_tests_of_flow F K slices htimes L
      (LateCutFamily.largeVolumeTrigger_vanishes_of_volumeVanishes F K slices htimes L hvol) hW1

end DifferentialGeometry.RicciFlow.LongTime
