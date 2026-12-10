module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer

public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false


open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem escape_sec_nonneg
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ) (A : ∀ i, (P i).ClosedSlab (a i) (s i))
    (x : ∀ i, ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (A i).flow.scalar (s i) (x i).val)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ i, Perelman.PhiAlmostNonnegative
      ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow (Ico (a i) (s i)) Phi)
    {f : ℕ → ℕ} (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (F : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric ((A i).flow.scalar (s i) (x i).val)
              (zero_lt_one.trans_le (hQ i)) ((A i).endpointTerminalLimitMetric (P i)).metric } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
    (M : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hQlim : Tendsto (fun n => (A (f n)).flow.scalar (s (f n)) (x (f n)).val) atTop atTop) :
    ∀ z : Pl.M, SectionalBoundedBelowAt Pl.metric z 0 := by
  intro z v w
  have h := metricRm04StandardAt_nonneg_of_normalized_terminal_pinching P a s A x hQ hPhi hpinch
    Pl F M hcanonical hQlim z v w
  simpa only [zero_mul] using h

theorem slice_escape_sec_nonneg {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {Fs : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P₀ g₀} {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile Fs δ)
    (sl : ℕ → RegularSlice Fs.observation)
    (x : ∀ i, ((sliceSlab Fs (sl i)).restrictIncoming le_rfl
      (sliceSlab Fs (sl i)).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (sliceSlab Fs (sl i)).flow.scalar (sl i).time (x i).val)
    {f : ℕ → ℕ} (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (F : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((sliceSlab Fs (sl i)).restrictIncoming le_rfl
              (sliceSlab Fs (sl i)).lt le_rfl).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric ((sliceSlab Fs (sl i)).flow.scalar (sl i).time (x i).val)
              (zero_lt_one.trans_le (hQ i)) ((sliceSlab Fs (sl i)).endpointTerminalLimitMetric
                ((sliceHistory Fs (sl i)).stage
                  (Fin.last (sliceHistory Fs (sl i)).eventCount))).metric } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
    (M : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hQlim : Tendsto (fun n => (sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time
      (x (f n)).val) atTop atTop) :
    ∀ z : Pl.M, SectionalBoundedBelowAt Pl.metric z 0 := by
  obtain ⟨phi, hadm, hphi⟩ := slice_pinching Hp
  exact escape_sec_nonneg
    (fun i => (sliceHistory Fs (sl i)).stage (Fin.last (sliceHistory Fs (sl i)).eventCount))
    (fun i => (sliceHistory Fs (sl i)).time (Fin.last (sliceHistory Fs (sl i)).eventCount))
    (fun i => (sl i).time) (fun i => sliceSlab Fs (sl i)) x hQ hadm
    (fun i => (hphi (sl i)).2.2) Pl F M hcanonical hQlim

end DifferentialGeometry.RicciFlow.LongTime
