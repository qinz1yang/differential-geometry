module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_age_normalized_pinching :
    ∃ Phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
        [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]
        (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) (a Q : ℝ) (hQ : 0 < Q) (x : X),
        0 < a → InFixedHamiltonIveyRegion g a x →
        curvatureOperatorLowerBoundAt (scaleMetric Q hQ g) x
          (metricAlgebraicCurvatureTensorAt (scaleMetric Q hQ g) x)
          (DifferentialGeometry.Analysis.rescalePinchingFunction (a * Q) Phi
            (metricScalarAt (scaleMetric Q hQ g) x)) := by
  obtain ⟨Phi, hPhi, hbound⟩ :=
    exists_admissiblePinchingFunction_neg_le_of_fixedHamiltonIveyRegion
      (a₀ := 1) zero_lt_one
  refine ⟨Phi, hPhi, ?_⟩
  intro X _ _ _ _ g a Q hQ x ha hfixed
  let g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X :=
    scaleMetric a⁻¹ (inv_pos.mpr ha) g
  have hfixed₀ : InFixedHamiltonIveyRegion g₀ 1 x := by
    rw [inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion]
    have hpair : (metricScalarAt g x,
        2 * leastCurvatureOperatorEigenvalueAt g x
          (metricAlgebraicCurvatureTensorAt g x)) ∈ fixedHamiltonIveyRegion a :=
      (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion g a x).mp hfixed
    have hscaled := (mem_fixedHamiltonIveyRegion_scale_iff (c := a⁻¹)
      (inv_pos.mpr ha) a (metricScalarAt g x)
      (2 * leastCurvatureOperatorEigenvalueAt g x
        (metricAlgebraicCurvatureTensorAt g x))).mpr hpair
    rw [inv_mul_cancel₀ ha.ne'] at hscaled
    have hpair₀ : (metricScalarAt g₀ x,
        2 * leastCurvatureOperatorEigenvalueAt g₀ x
          (metricAlgebraicCurvatureTensorAt g₀ x)) =
        (metricScalarAt g x / a⁻¹,
          2 * leastCurvatureOperatorEigenvalueAt g x
            (metricAlgebraicCurvatureTensorAt g x) / a⁻¹) := by
      have hν : leastCurvatureOperatorEigenvalueAt g₀ x
          (metricAlgebraicCurvatureTensorAt g₀ x) =
          leastCurvatureOperatorEigenvalueAt g x
            (metricAlgebraicCurvatureTensorAt g x) / a⁻¹ := by
        simpa only [g₀] using
          (DifferentialGeometry.Geometry.Curvature.leastCurvatureOperatorEigenvalueAt_scaleMetric
            g a⁻¹ (inv_pos.mpr ha) x)
      rw [metricScalarAt_scaleMetric, hν]
      congr 1 <;> field_simp
    rw [hpair₀]
    exact hscaled
  have hg₀ := DifferentialGeometry.RicciFlow.Surgery.Topology.curvatureOperatorLowerBoundAt_of_fixedHamiltonIveyRegion hPhi hbound g₀ le_rfl x hfixed₀
  have hscaledbound :
      curvatureOperatorLowerBoundAt (scaleMetric (a * Q) (mul_pos ha hQ) g₀) x
        (metricAlgebraicCurvatureTensorAt (scaleMetric (a * Q) (mul_pos ha hQ) g₀) x)
        ((a * Q)⁻¹ * Phi (metricScalarAt g₀ x)) := by
    refine (curvatureOperatorLowerBoundAt_scaleMetric_iff g₀ (a * Q)
      (mul_pos ha hQ) x ((a * Q)⁻¹ * Phi (metricScalarAt g₀ x))).mpr ?_
    convert hg₀ using 2
    field_simp
  have hmetric : scaleMetric (a * Q) (mul_pos ha hQ) g₀ =
      scaleMetric Q hQ g := by
    ext y v w
    simp only [g₀, scaleMetric_inner]
    field_simp [ha.ne']
  rw [hmetric] at hscaledbound
  have hscalar₀ : metricScalarAt g₀ x = a * metricScalarAt g x := by
    simp only [g₀, metricScalarAt_scaleMetric, inv_inv]
  rw [hscalar₀] at hscaledbound
  simp only [DifferentialGeometry.Analysis.rescalePinchingFunction, metricScalarAt_scaleMetric]
  have harg : (a * Q) * (Q⁻¹ * metricScalarAt g x) = a * metricScalarAt g x := by
    field_simp [hQ.ne']
  rw [harg]
  exact hscaledbound

theorem exists_history_pinching {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords F q) :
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

theorem exists_history_slice_rescaled_pinching {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords F q) :
    ∃ (a₀ : ℝ) (Phi : ℝ → ℝ), 0 < a₀ ∧ DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (Q : ℝ) (hQ : 0 < Q) (x : (H.stageAt t).Carrier),
        curvatureOperatorLowerBoundAt
          (scaleMetric Q hQ (H.stageMetric (H.activeStage t) t)) x
          (metricAlgebraicCurvatureTensorAt
            (scaleMetric Q hQ (H.stageMetric (H.activeStage t) t)) x)
          (DifferentialGeometry.Analysis.rescalePinchingFunction (((a₀ : ℝ) + t) * Q) Phi
            (metricScalarAt (scaleMetric Q hQ (H.stageMetric (H.activeStage t) t)) x)) := by
  obtain ⟨a₀, ha₀, hhist⟩ := exists_history_pinching F records
  obtain ⟨Phi, hPhi, hbound⟩ := exists_age_normalized_pinching.{u}
  refine ⟨a₀, Phi, ha₀, hPhi, ?_⟩
  intro n H t Q hQ x
  have hage : 0 < a₀ + (t : ℝ) := add_pos_of_pos_of_nonneg ha₀ t.property.1
  have hfixed := (hhist n (H.activeStage t) t (H.activeStage_mem t) x).1
  exact hbound (H.stageAt t).Carrier (H.stageMetric (H.activeStage t) t)
    (a₀ + t) Q hQ x hage hfixed

def historySliceSeq {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ind : ℕ → ℕ)
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (x : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel where
  obj n :=
    { M := ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier
      basepoint := x n
      metric := scaleMetric (Q n) (hQ n) ((F.tower.history (ind n)).toHistory.stageMetric
        ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) }

theorem curvatureOperator_nonnegative_of_history_slice_limit
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords F q) (ind : ℕ → ℕ)
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (x : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (limit : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (maps : Convergence.PointedRiemannianConvergenceMaps (historySliceSeq F ind s x Q hQ) limit σ)
    (Mconv : Convergence.MetricConvergenceData maps)
    (hcanonical : ∀ n, Mconv.domain n = CanonicalMetricCompactness.canonicalSourceData maps n)
    (hgrow : Tendsto (fun n => (1 + (s n : ℝ)) * Q n) atTop atTop) :
    ∀ z : limit.M, metricAlgebraicCurvatureTensorAt limit.metric z ∈
      algebraicCurvatureOperatorNonnegativeCone := by
  obtain ⟨a₀, Phi, ha₀, hPhi, hpin⟩ := exists_history_slice_rescaled_pinching F records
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
  let X := historySliceSeq F ind s x Q hQ
  have hpinching (n : ℕ) (z : (X.obj n).M) :
      curvatureOperatorLowerBoundAt (X.obj n).metric z
        (metricAlgebraicCurvatureTensorAt (X.obj n).metric z)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (lam n) Phi (metricScalarAt (X.obj n).metric z)) :=
    hpin (ind n) (s n) (Q n) (hQ n) z
  exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.curvatureOperator_nonnegative_of_pointed_admissible_pinching_eventually
    Mconv hcanonical hPhi lam hlamPos (hlam.comp hσ.tendsto_atTop)
    (Eventually.of_forall fun n => hpinching (σ n))

theorem curvatureOperator_nonnegative_of_history_slice_limit_of_scale
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords F q) (ind : ℕ → ℕ)
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (x : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (limit : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (maps : Convergence.PointedRiemannianConvergenceMaps (historySliceSeq F ind s x Q hQ) limit σ)
    (Mconv : Convergence.MetricConvergenceData maps)
    (hcanonical : ∀ n, Mconv.domain n = CanonicalMetricCompactness.canonicalSourceData maps n)
    (hQtop : Tendsto Q atTop atTop) :
    ∀ z : limit.M, metricAlgebraicCurvatureTensorAt limit.metric z ∈
      algebraicCurvatureOperatorNonnegativeCone := by
  refine curvatureOperator_nonnegative_of_history_slice_limit F records ind s x Q hQ
    σ hσ limit maps Mconv hcanonical (tendsto_atTop_mono (fun n => ?_) hQtop)
  have hs : (0 : ℝ) ≤ s n := (s n).property.1
  nlinarith [hQ n]

theorem curvatureOperator_nonnegative_of_history_slice_limit_of_age
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords F q) (ind : ℕ → ℕ)
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (x : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (limit : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (maps : Convergence.PointedRiemannianConvergenceMaps (historySliceSeq F ind s x Q hQ) limit σ)
    (Mconv : Convergence.MetricConvergenceData maps)
    (hcanonical : ∀ n, Mconv.domain n = CanonicalMetricCompactness.canonicalSourceData maps n)
    (hage : Tendsto (fun n => (s n : ℝ) * Q n) atTop atTop) :
    ∀ z : limit.M, metricAlgebraicCurvatureTensorAt limit.metric z ∈
      algebraicCurvatureOperatorNonnegativeCone := by
  refine curvatureOperator_nonnegative_of_history_slice_limit F records ind s x Q hQ
    σ hσ limit maps Mconv hcanonical (tendsto_atTop_mono (fun n => ?_) hage)
  nlinarith [hQ n]

end DifferentialGeometry.RicciFlow.LongTime
