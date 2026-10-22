import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SurgerySuppliesC11S
import DifferentialGeometry.Geometry.Curvature.OperatorScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PointedPinchingLimit

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_age_normalized_pinching_P6A :
    ∃ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X]
        (g : SmoothRiemannianMetric ThreeModel X) (a Q : ℝ) (hQ : 0 < Q) (x : X),
        0 < a → InFixedHamiltonIveyRegion g a x →
        curvatureOperatorLowerBoundAt (scaleMetric Q hQ g) x
          (metricAlgebraicCurvatureTensorAt (scaleMetric Q hQ g) x)
          (rescalePinchingFunction (a * Q) Phi
            (metricScalarAt (scaleMetric Q hQ g) x)) := by
  obtain ⟨Phi, hPhi, hbound⟩ :=
    exists_admissiblePinchingFunction_neg_le_of_fixedHamiltonIveyRegion
      (a₀ := 1) zero_lt_one
  refine ⟨Phi, hPhi, ?_⟩
  intro X _ _ _ _ g a Q hQ x ha hfixed
  set R := metricScalarAt g x with hRdef
  set ν := leastCurvatureOperatorEigenvalueAt g x (metricAlgebraicCurvatureTensorAt g x)
    with hνdef
  have hpair : (R, 2 * ν) ∈ fixedHamiltonIveyRegion a :=
    (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion g a x).mp hfixed
  have hscaled := (mem_fixedHamiltonIveyRegion_scale_iff (inv_pos.mpr ha)
    a R (2 * ν)).mpr hpair
  rw [inv_mul_cancel₀ ha.ne'] at hscaled
  have hunit : (a * R, a * (2 * ν)) ∈ fixedHamiltonIveyRegion 1 := by
    simpa only [div_inv_eq_mul, mul_comm] using hscaled
  have htwo := hbound 1 le_rfl (a * R) (a * (2 * ν)) hunit
  have hpos := hPhi.pos (a * R)
  have hneg : -(a * ν) ≤ Phi (a * R) := by nlinarith
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (scaleMetric Q hQ g) x (by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp)
  apply (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
    basis horth).mpr
  rw [DifferentialGeometry.Geometry.Curvature.leastCurvatureOperatorEigenvalueAt_scaleMetric]
  change -(ν / Q) ≤ rescalePinchingFunction (a * Q) Phi
    (metricScalarAt (scaleMetric Q hQ g) x)
  have harg : (a * Q) * (Q⁻¹ * R) = a * R := by
    calc
      _ = a * (Q * Q⁻¹) * R := by ring
      _ = _ := by rw [mul_inv_cancel₀ hQ.ne', mul_one]
  calc
    -(ν / Q) = -(a * ν) / (a * Q) := by
      field_simp [ha.ne', hQ.ne']
    _ ≤ Phi (a * R) / (a * Q) :=
      div_le_div_of_nonneg_right hneg (mul_pos ha hQ).le
    _ = rescalePinchingFunction (a * Q) Phi
        (metricScalarAt (scaleMetric Q hQ g) x) := by
      rw [rescalePinchingFunction, metricScalarAt_scaleMetric]
      change Phi (a * R) / (a * Q) = (a * Q)⁻¹ * Phi ((a * Q) * (Q⁻¹ * R))
      rw [harg, div_eq_mul_inv, mul_comm]

theorem exists_history_pinching_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords_C11S F q) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ n, ∀ j : Fin ((F.tower.history n).toHistory.eventCount + 1),
      ∀ t ∈ (F.tower.history n).toHistory.stageDomain j,
      ∀ x : ((F.tower.history n).toHistory.stage j).Carrier,
        InFixedHamiltonIveyRegion ((F.tower.history n).toHistory.stageMetric j t) (a₀ + t) x ∧
          -3 / (a₀ + t) ≤ metricScalarAt ((F.tower.history n).toHistory.stageMetric j t) x := by
  obtain ⟨a, ha, hfixed, hscalar⟩ :=
    exists_pos_inFixedHamiltonIveyRegion_and_scalar_lower_bound g
  refine ⟨a, ha, fun n => ?_⟩
  have hzero := (F.tower.initial n).fixedHamiltonIveyRegion_and_scalar_lower_bound
    hfixed hscalar
  exact ((F.tower.history n).toHistory.fixedHamiltonIveyRegion_and_scalar_lower
    (records n) ha hzero.1 hzero.2).1

theorem exists_history_slice_rescaled_pinching_P6A {P : OrientedThreeStage.{u}}
    {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords_C11S F q) :
    ∃ (a₀ : ℝ) (Phi : ℝ → ℝ), 0 < a₀ ∧ AdmissiblePinchingFunction Phi ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (Q : ℝ) (hQ : 0 < Q) (x : (H.stageAt t).Carrier),
        curvatureOperatorLowerBoundAt
          (scaleMetric Q hQ (H.stageMetric (H.activeStage t) t)) x
          (metricAlgebraicCurvatureTensorAt
            (scaleMetric Q hQ (H.stageMetric (H.activeStage t) t)) x)
          (rescalePinchingFunction (((a₀ : ℝ) + t) * Q) Phi
            (metricScalarAt (scaleMetric Q hQ (H.stageMetric (H.activeStage t) t)) x)) := by
  obtain ⟨a₀, ha₀, hhist⟩ := exists_history_pinching_P6A F records
  obtain ⟨Phi, hPhi, hbound⟩ := exists_age_normalized_pinching_P6A.{u}
  refine ⟨a₀, Phi, ha₀, hPhi, ?_⟩
  intro n H t Q hQ x
  have hage : 0 < a₀ + (t : ℝ) := add_pos_of_pos_of_nonneg ha₀ t.property.1
  have hfixed := (hhist n (H.activeStage t) t (H.activeStage_mem t) x).1
  exact hbound (H.stageAt t).Carrier (H.stageMetric (H.activeStage t) t)
    (a₀ + t) Q hQ x hage hfixed

def historySliceSeq_P6A {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ind : ℕ → ℕ)
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (x : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) : PointedRiemannianSeq.{u, 0, 0} ThreeModel where
  obj n :=
    { M := ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier
      basepoint := x n
      metric := scaleMetric (Q n) (hQ n) ((F.tower.history (ind n)).toHistory.stageMetric
        ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) }

theorem curvatureOperator_nonnegative_of_history_slice_limit_P6A
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords_C11S F q) (ind : ℕ → ℕ)
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (x : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (limit : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (maps : PointedRiemannianConvergenceMaps (historySliceSeq_P6A F ind s x Q hQ) limit σ)
    (Mconv : MetricConvergenceData maps)
    (hcanonical : ∀ n, Mconv.domain n = CanonicalMetricCompactness.canonicalSourceData maps n)
    (hgrow : Tendsto (fun n => (1 + (s n : ℝ)) * Q n) atTop atTop) :
    ∀ z : limit.M, metricAlgebraicCurvatureTensorAt limit.metric z ∈
      algebraicCurvatureOperatorNonnegativeCone := by
  obtain ⟨a₀, Phi, ha₀, hPhi, hpin⟩ := exists_history_slice_rescaled_pinching_P6A F records
  let lam : ℕ → ℝ := fun n => (a₀ + (s n : ℝ)) * Q n
  have hlamPos (n : ℕ) : 0 < lam n :=
    mul_pos (add_pos_of_pos_of_nonneg ha₀ (s n).property.1) (hQ n)
  have hc : 0 < min a₀ 1 := lt_min ha₀ one_pos
  have hlam : Tendsto lam atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (hgrow.const_mul_atTop hc)
    have hs : (0 : ℝ) ≤ s n := (s n).property.1
    have h1 : min a₀ 1 * (1 + (s n : ℝ)) ≤ a₀ + s n := by
      have hm1 : min a₀ 1 ≤ a₀ := min_le_left _ _
      have hm2 : min a₀ 1 ≤ 1 := min_le_right _ _
      nlinarith
    calc min a₀ 1 * ((1 + (s n : ℝ)) * Q n) = (min a₀ 1 * (1 + (s n : ℝ))) * Q n := by ring
      _ ≤ (a₀ + s n) * Q n := mul_le_mul_of_nonneg_right h1 (hQ n).le
  let X := historySliceSeq_P6A F ind s x Q hQ
  have hpinching (n : ℕ) (z : (X.obj n).M) :
      curvatureOperatorLowerBoundAt (X.obj n).metric z
        (metricAlgebraicCurvatureTensorAt (X.obj n).metric z)
        (rescalePinchingFunction (lam n) Phi (metricScalarAt (X.obj n).metric z)) :=
    hpin (ind n) (s n) (Q n) (hQ n) z
  exact curvatureOperator_nonnegative_of_pointed_admissible_pinching_eventually
    Mconv hcanonical hPhi lam hlamPos (hlam.comp hσ.tendsto_atTop)
    (Eventually.of_forall fun n => hpinching (σ n))

theorem curvatureOperator_nonnegative_of_history_slice_limit_of_scale_P6A
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords_C11S F q) (ind : ℕ → ℕ)
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (x : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (limit : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (maps : PointedRiemannianConvergenceMaps (historySliceSeq_P6A F ind s x Q hQ) limit σ)
    (Mconv : MetricConvergenceData maps)
    (hcanonical : ∀ n, Mconv.domain n = CanonicalMetricCompactness.canonicalSourceData maps n)
    (hQtop : Tendsto Q atTop atTop) :
    ∀ z : limit.M, metricAlgebraicCurvatureTensorAt limit.metric z ∈
      algebraicCurvatureOperatorNonnegativeCone := by
  refine curvatureOperator_nonnegative_of_history_slice_limit_P6A F records ind s x Q hQ
    σ hσ limit maps Mconv hcanonical (tendsto_atTop_mono (fun n => ?_) hQtop)
  have hs : (0 : ℝ) ≤ s n := (s n).property.1
  nlinarith [hQ n]

theorem curvatureOperator_nonnegative_of_history_slice_limit_of_age_P6A
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords_C11S F q) (ind : ℕ → ℕ)
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (x : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (limit : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
    (maps : PointedRiemannianConvergenceMaps (historySliceSeq_P6A F ind s x Q hQ) limit σ)
    (Mconv : MetricConvergenceData maps)
    (hcanonical : ∀ n, Mconv.domain n = CanonicalMetricCompactness.canonicalSourceData maps n)
    (hage : Tendsto (fun n => (s n : ℝ) * Q n) atTop atTop) :
    ∀ z : limit.M, metricAlgebraicCurvatureTensorAt limit.metric z ∈
      algebraicCurvatureOperatorNonnegativeCone := by
  refine curvatureOperator_nonnegative_of_history_slice_limit_P6A F records ind s x Q hQ
    σ hσ limit maps Mconv hcanonical (tendsto_atTop_mono (fun n => ?_) hage)
  nlinarith [hQ n]

end DifferentialGeometry.RicciFlow.LongTime
