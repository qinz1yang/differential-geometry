module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedSlabVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem closed_slab_volume_window_of_jets
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (b s : ℕ → ℝ)
    (A : ∀ n, (P n).ClosedSlab (b n) (s n)) (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n)
    (x : ∀ n, ((A n).restrictIncoming le_rfl (A n).lt le_rfl).terminalRegularOpen)
    (ε C1 C2 : ℝ) {rho : ℝ}
    (hcan : ∀ᶠ n in atTop,
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((A n).flow.metric (s n)) ε C1 C2 (x n).val,
        W.capTubeHasNeckChart ε ∧ ∃ y ∈ connectedComponent (x n).val,
          C2 * metricScalarAt ((A n).flow.metric (s n)) y <
            metricScalarAt ((A n).flow.metric (s n)) (x n).val) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := ((A n).restrictIncoming le_rfl (A n).lt le_rfl).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (hQ n) ((A n).endpointTerminalLimitMetric (P n)).metric } }
    (∀ R : ℝ, 0 < R → R < rho → ∀ k : ℕ, ∃ J : ℝ, 0 ≤ J ∧
      ∀ᶠ n in atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R k J) →
    ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
        ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (hQ n) ((A n).endpointTerminalLimitMetric (P n)).metric) (x n) r,
          ENNReal.ofReal (κ * a ^ 3) ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel _
            (scaleMetric (Q n) (hQ n) ((A n).endpointTerminalLimitMetric (P n)).metric)
            (riemannianBallOf
              (scaleMetric (Q n) (hQ n) ((A n).endpointTerminalLimitMetric (P n)).metric) y a) := by
  dsimp only
  intro hjets r R hr hrR hRrho C hC
  obtain ⟨J, hJ, hbound⟩ := hjets R (hr.trans hrR) hRrho 0
  obtain ⟨a, κ, ha, hκ, haR, haC, hvol⟩ :=
    exists_closed_slab_inner_volume.{u} ε C1 C2 hr.le hrR hJ hC
  refine ⟨a, κ, ha, hκ, haR, haC, ?_⟩
  filter_upwards [hcan, hbound] with n hn hJn
  obtain ⟨W, hchart, y, hy, hgap⟩ := hn
  apply hvol (A n) (Q n) (hQ n) (x n) W hchart y hy hgap
  intro z hz
  have h := hJn z hz
  change Real.sqrt (normSq0S
    (scaleMetric (Q n) (hQ n) ((A n).endpointTerminalLimitMetric (P n)).metric)
    z 4 (metricRm04
      (scaleMetric (Q n) (hQ n) ((A n).endpointTerminalLimitMetric (P n)).metric) z)) ≤ J at h
  rw [metricRm04_apply] at h
  exact h

end DifferentialGeometry.RicciFlow.LongTime
