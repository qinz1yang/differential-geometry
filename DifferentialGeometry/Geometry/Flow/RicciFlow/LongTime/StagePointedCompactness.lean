module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.IncompleteLocal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.InnerBallVolumeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessTransport

public section
section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_stage_scaled_inner_volume (ε C1 C2 : ℝ) {S R J C : ℝ}
    (hS : 0 ≤ S) (hSR : S < R) (hJ : 0 ≤ J) (hC : 0 ≤ C) :
    ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ S + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
        (Q : ℝ) (hQ : 0 < Q) (p : P.Carrier)
        (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g ε C1 C2 p), W.capTubeHasNeckChart ε →
        ∀ y ∈ connectedComponent p, C2 * metricScalarAt g y < metricScalarAt g p →
        (∀ z ∈ riemannianClosedBallOf (scaleMetric Q hQ g) p R,
          Real.sqrt (normSq0S (scaleMetric Q hQ g) z 4
            (metricRm04At (scaleMetric Q hQ g) z)) ≤ J) →
        ∀ x ∈ riemannianClosedBallOf (scaleMetric Q hQ g) p S,
          ENNReal.ofReal (κ * a ^ 3) ≤
            riemannianVolumeMeasure ThreeModel P.Carrier (scaleMetric Q hQ g)
              (riemannianBallOf (scaleMetric Q hQ g) x a) := by
  obtain ⟨a, κ, ha, hκ, haR, haC, hvol⟩ :=
    exists_inner_ball_volume_of_canonical_curvature.{u} ε C1 C2 hS hSR hJ hC
  refine ⟨a, κ, ha, hκ, haR, haC, ?_⟩
  intro P g Q hQ p W hchart y hy hgap hRm x hx
  have hgapQ : C2 * metricScalarAt (scaleMetric Q hQ g) y <
      metricScalarAt (scaleMetric Q hQ g) p := by
    simp only [metricScalarAt_scaleMetric]
    calc
      _ = Q⁻¹ * (C2 * metricScalarAt g y) := by ring
      _ < _ := mul_lt_mul_of_pos_left hgap (inv_pos.mpr hQ)
  exact hvol (W.scaleMetric Q hQ) (hchart.scaleMetric Q hQ) y hy hgapQ hRm x hx

theorem stage_volume_window_of_jets
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : ∀ n, (P n).Metric)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) (x : ∀ n, (P n).Carrier)
    (ε C1 C2 : ℝ) {rho : ℝ}
    (hcan : ∀ᶠ n in atTop,
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (g n) ε C1 C2 (x n),
        W.capTubeHasNeckChart ε ∧ ∃ y ∈ connectedComponent (x n),
          C2 * metricScalarAt (g n) y < metricScalarAt (g n) (x n)) :
    let X : PointedRiemannianSeq.{u, 0, 0} ThreeModel :=
      { obj := fun n =>
          { M := (P n).Carrier
            basepoint := x n
            metric := scaleMetric (Q n) (hQ n) (g n) } }
    (∀ R : ℝ, 0 < R → R < rho → ∀ k : ℕ, ∃ J : ℝ, 0 ≤ J ∧
      ∀ᶠ n in atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R k J) →
    ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
        ∀ᶠ n in atTop,
          ∀ y ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
            ENNReal.ofReal (κ * a ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
              riemannianVolumeMeasure ThreeModel (X.obj n).M (X.obj n).metric
                (riemannianBallOf (X.obj n).metric y a) := by
  dsimp only
  intro hjets r R hr hrR hRrho C hC
  obtain ⟨J, hJ, hbound⟩ := hjets R (hr.trans hrR) hRrho 0
  obtain ⟨a, κ, ha, hκ, haR, haC, hvol⟩ :=
    exists_stage_scaled_inner_volume.{u} ε C1 C2 hr.le hrR hJ hC
  refine ⟨a, κ, ha, hκ, haR, haC, ?_⟩
  filter_upwards [hcan, hbound] with n hn hJn
  obtain ⟨W, hchart, y, hy, hgap⟩ := hn
  have hRm : ∀ z ∈ riemannianClosedBallOf (scaleMetric (Q n) (hQ n) (g n)) (x n) R,
      Real.sqrt (normSq0S (scaleMetric (Q n) (hQ n) (g n)) z 4
        (metricRm04At (scaleMetric (Q n) (hQ n) (g n)) z)) ≤ J := by
    intro z hz
    have h := hJn z hz
    change Real.sqrt (normSq0S (scaleMetric (Q n) (hQ n) (g n)) z 4
      (metricRm04 (scaleMetric (Q n) (hQ n) (g n)) z)) ≤ J at h
    rw [metricRm04_apply] at h
    exact h
  have hv := hvol (Q n) (hQ n) (x n) W hchart y hy hgap hRm
  simpa only [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, finrank_euclideanSpace, Fintype.card_fin] using hv

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_stage_pointed_convergence_of_jets
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : ∀ n, (P n).Metric)
    (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) (x : ∀ n, (P n).Carrier)
    (ε C1 C2 : ℝ) {rho : ℝ} (hrho : 0 < rho)
    (hcan : ∀ᶠ n in atTop,
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (g n) ε C1 C2 (x n),
        W.capTubeHasNeckChart ε ∧ ∃ y ∈ connectedComponent (x n),
          C2 * metricScalarAt (g n) y < metricScalarAt (g n) (x n)) :
    let X : PointedRiemannianSeq.{u, 0, 0} ThreeModel :=
      { obj := fun n =>
          { M := (P n).Carrier
            basepoint := x n
            metric := scaleMetric (Q n) (hQ n) (g n) } }
    (∀ R : ℝ, 0 < R → R < rho → ∀ k : ℕ, ∃ J : ℝ, 0 ≤ J ∧
      ∀ᶠ n in atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R k J) →
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
      ∃ (L : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
        (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent L f),
        let U := fun i => connectedComponentOpen (I := ThreeModel) (X.obj i).basepoint
        let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
        let F' := F.liftTargetOpen U hp
        ∃ C : Convergence.MetricConvergenceData F',
        (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
        (∀ x : L.M, riemannianEDistOf L.metric L.basepoint x < ENNReal.ofReal rho) ∧
        (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf L.metric L.basepoint R)) ∧
        (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint
          (r n) ⊆ F'.target n) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ x ∈ F'.source n, ∀ v : TangentSpace ThreeModel x,
          (1 - eps) * L.metric.inner x v v ≤
            (X.obj (f n)).metric.inner (F'.map n x) (mfderiv ThreeModel ThreeModel (F'.map n) x v)
              (mfderiv ThreeModel ThreeModel (F'.map n) x v) ∧
          (X.obj (f n)).metric.inner (F'.map n x) (mfderiv ThreeModel ThreeModel (F'.map n) x v)
              (mfderiv ThreeModel ThreeModel (F'.map n) x v) ≤
            (1 + eps) * L.metric.inner x v v := by
  intro X hjets
  refine exists_pointed_convergence_with_uniform_metric_bounds_on_base_components X hrho ?_
    hjets (stage_volume_window_of_jets P g Q hQ x ε C1 C2 hcan hjets)
  intro R _hR _hRrho
  exact Eventually.of_forall fun n =>
    (Geometry.Metric.isClosed_riemannianClosedBallOf (X.obj n).metric
      (X.obj n).basepoint R).isCompact

end DifferentialGeometry.RicciFlow.LongTime
